module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jeremy Tan, "An attack on Zarankiewicz's
   problem through SAT solving", arXiv:2203.02283, https://arxiv.org/abs/2203.02283. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.GroupTheory.Perm.Basic
public import Papers.arxiv_2203_02283.CoveringsPacking449Case12
public import Papers.arxiv_2203_02283.Defs

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Papers.arxiv_2203_02283.CoveringsBase

/-!
# Case 3 Combinatorics and `Fin 6` Cubic Graph Classification (`arXiv:2203.02283`)

This module provides degree bounds (`35 ≤ deg v ≤ 42`), triple-counting bounds and 3-regularity
for triple-sum equality, existence of 9-block triples in both `GE40` and `EQ39` regimes, and the
pointed classification of 3-regular simple graphs on `Fin 6` (`K_{3,3}` and triangular prism) for
`T_{4,4}(9) ≤ 69`.
-/

public section

open Finset

namespace Papers.arxiv_2203_02283

/-! ### 1. Degree Bounds and Double-Counting Helpers -/

private lemma count_le_one_of_xOf_le_one {C : Multiset (Finset (Fin 9))}
    (hC5 : ∀ E ∈ C, E.card = 5) (hx1 : ∀ j : Fin 126, xOf C j ≤ 1)
    (E : Finset (Fin 9)) : C.count E ≤ 1 := by
  by_cases hE : E ∈ C
  · rcases forall_card_five_exists_s5Set E (hC5 E hE) with ⟨j, rfl⟩
    exact hx1 j
  · simp [Multiset.count_eq_zero.mpr hE]

lemma mem_mapPacking_iff (g : Equiv.Perm (Fin 9)) (C : Multiset (Finset (Fin 9)))
    (E : Finset (Fin 9)) :
    E ∈ mapPacking g C ↔ E.map g.symm.toEmbedding ∈ C := by
  rw [mapPacking_eq, Multiset.mem_map]
  constructor
  · rintro ⟨F, hF, rfl⟩
    have : (F.map g.toEmbedding).map g.symm.toEmbedding = F := by ext x; simp
    simpa [this] using hF
  · intro h
    refine ⟨E.map g.symm.toEmbedding, h, ?_⟩
    ext x; simp

lemma xOf_mapPacking_le_one (g : Equiv.Perm (Fin 9)) {C : Multiset (Finset (Fin 9))}
    (hx1 : ∀ j : Fin 126, xOf C j ≤ 1) :
    ∀ j : Fin 126, xOf (mapPacking g C) j ≤ 1 := fun j ↦ by
  have hsj : ((s5Set j).map g.symm.toEmbedding).card = 5 := by simp [s5Set_card j]
  rcases forall_card_five_exists_s5Set ((s5Set j).map g.symm.toEmbedding) hsj with ⟨k, hk⟩
  have hmk : (s5Set k).map g.toEmbedding = s5Set j := by rw [hk]; ext y; simp
  have hcnt := count_mapPacking_eq g C (s5Set k)
  rw [hmk] at hcnt
  rw [xOf_eq, hcnt]; exact hx1 k

lemma degX_mapPacking (g : Equiv.Perm (Fin 9)) {C : Multiset (Finset (Fin 9))}
    (hC5 : ∀ E ∈ C, E.card = 5) (v : Fin 9) :
    degX (xOf (mapPacking g C)) v = degX (xOf C) (g.symm v) := by
  have hC' : ∀ E ∈ mapPacking g C, E.card = 5 := by
    intro E hE
    rw [mapPacking_eq] at hE; rcases Multiset.mem_map.mp hE with ⟨F, hF, rfl⟩
    simp [hC5 F hF]
  rw [degX_xOf hC' v, degX_xOf hC5 (g.symm v), mapPacking_eq, Multiset.filter_map,
    Multiset.card_map]
  congr 1
  refine Multiset.filter_congr fun F _ ↦ ?_
  simp only [Function.comp_def, Finset.mem_map, Equiv.coe_toEmbedding]
  constructor
  · rintro ⟨x, hx, hxv⟩
    have : x = g.symm v := by rw [← hxv, g.symm_apply_apply]
    exact this ▸ hx
  · intro h
    exact ⟨g.symm v, h, g.apply_symm_apply v⟩

lemma pair8X_mapPacking (g : Equiv.Perm (Fin 9)) (hg8 : g 8 = 8)
    {C : Multiset (Finset (Fin 9))} (hC5 : ∀ E ∈ C, E.card = 5) (v : Fin 9) :
    pair8X (xOf (mapPacking g C)) v = pair8X (xOf C) (g.symm v) := by
  have hC' : ∀ E ∈ mapPacking g C, E.card = 5 := by
    intro E hE
    rw [mapPacking_eq] at hE; rcases Multiset.mem_map.mp hE with ⟨F, hF, rfl⟩
    simp [hC5 F hF]
  have hgs8 : g.symm 8 = 8 := g.symm_apply_eq.mpr hg8.symm
  rw [pair8X_xOf hC' v, pair8X_xOf hC5 (g.symm v), mapPacking_eq,
    Multiset.filter_map, Multiset.card_map]
  congr 1
  refine Multiset.filter_congr fun F _ ↦ ?_
  simp only [Function.comp_def, Finset.mem_map, Equiv.coe_toEmbedding]
  constructor
  · rintro ⟨⟨x8, hx8, hx8eq⟩, ⟨xv, hxv, hxveq⟩⟩
    have hx8' : x8 = 8 := g.injective (hx8eq.trans hg8.symm)
    have hxv' : xv = g.symm v := by rw [← hxveq, g.symm_apply_apply]
    exact ⟨hx8' ▸ hx8, hxv' ▸ hxv⟩
  · rintro ⟨h8, hv⟩
    exact ⟨⟨8, h8, hg8⟩, ⟨g.symm v, hv, g.apply_symm_apply v⟩⟩

private lemma sum_coverCount_eq (C : Multiset (Finset (Fin 9))) (F : Finset (Finset (Fin 9))) :
    ∑ S ∈ F, coverCount C S = (C.map fun E ↦ (F.filter (· ⊆ E)).card).sum := by
  induction C using Multiset.induction_on with
  | empty => simp [coverCount_def]
  | cons E M ih =>
      rw [Multiset.map_cons, Multiset.sum_cons, ← ih, add_comm]
      have hstep : ∀ S ∈ F,
          coverCount (E ::ₘ M) S = coverCount M S + if S ⊆ E then 1 else 0 := fun S _ ↦ by
        rw [coverCount_def, coverCount_def, Multiset.filter_cons]
        split_ifs <;> simp
      rw [Finset.sum_congr rfl hstep, Finset.sum_add_distrib, Finset.card_filter]

private lemma sum_degX_eq : ∀ (C : Multiset (Finset (Fin 9))),
    (∀ E ∈ C, E.card = 5) → ∑ v : Fin 9, degX (xOf C) v = 5 * C.card := by
  intro C hC5
  simp_rw [degX_xOf hC5]
  induction C using Multiset.induction_on with
  | empty => simp
  | cons E M ih =>
      have hE : E.card = 5 := hC5 E (Multiset.mem_cons_self E M)
      have hstep : ∀ v : Fin 9,
          ((E ::ₘ M).filter fun F ↦ v ∈ F).card =
            (if v ∈ E then 1 else 0) + (M.filter fun F ↦ v ∈ F).card := fun v ↦ by
        rw [Multiset.filter_cons]; split_ifs <;> simp [Nat.add_comm]
      simp_rw [hstep, Finset.sum_add_distrib]
      rw [ih fun F hF ↦ hC5 F (Multiset.mem_cons_of_mem hF), Multiset.card_cons]
      have hsumE : (∑ v : Fin 9, if v ∈ E then 1 else 0) = 5 := by
        rw [← Finset.card_filter]; simpa using hE
      rw [hsumE]; omega

private lemma sum_degX_eq_350 {C : Multiset (Finset (Fin 9))}
    (hC5 : ∀ E ∈ C, E.card = 5) (hcard : C.card = 70) :
    ∑ v : Fin 9, degX (xOf C) v = 350 := by
  rw [sum_degX_eq C hC5, hcard]

private lemma injOn_insert {α : Type*} [DecidableEq α] (v : α)
    (A : Finset (Finset α)) (hA : ∀ S ∈ A, v ∉ S) :
    (A : Set (Finset α)).InjOn (insert v) := by
  intro S₁ hS₁ S₂ hS₂ heq
  have h1 := Finset.erase_insert (hA S₁ hS₁)
  have h2 := Finset.erase_insert (hA S₂ hS₂)
  rw [← h1, ← h2, heq]

lemma degX_le_42 {C : Multiset (Finset (Fin 9))}
    (hC : IsPacking 4 4 9 C) (v : Fin 9) : degX (xOf C) v ≤ 42 := by
  rw [isPacking_iff] at hC
  let G : Finset (Finset (Fin 9)) := ((Finset.univ : Finset (Fin 9)).erase v).powersetCard 3
  let F : Finset (Finset (Fin 9)) := G.image (insert v)
  have hG_nmem : ∀ S ∈ G, v ∉ S := fun S hS hv ↦
    (Finset.mem_erase.mp ((Finset.mem_powersetCard.mp hS).1 hv)).1 rfl
  have hF_card : F.card = 56 := by
    rw [Finset.card_image_of_injOn (injOn_insert v G hG_nmem)]
    simp only [G, Finset.card_powersetCard, Finset.card_erase_of_mem (Finset.mem_univ _),
      Finset.card_univ, Fintype.card_fin]
    decide
  have hF_four : ∀ S ∈ F, S.card = 4 := by
    intro S hS
    rcases Finset.mem_image.mp hS with ⟨T, hT, rfl⟩
    rw [Finset.card_insert_of_notMem (hG_nmem T hT), (Finset.mem_powersetCard.mp hT).2]
  have hterm : ∀ E ∈ C, (F.filter (· ⊆ E)).card = if v ∈ E then 4 else 0 := by
    intro E hE
    have hE5 : E.card = 5 := hC.1 E hE
    by_cases hv : v ∈ E
    · simp only [hv, ↓reduceIte]
      have hsub : F.filter (· ⊆ E) = ((E.erase v).powersetCard 3).image (insert v) := by
        ext S
        simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_powersetCard, F, G]
        constructor
        · rintro ⟨⟨T, ⟨hTu, hT3⟩, rfl⟩, hTE⟩
          have hvT : v ∉ T := fun h ↦ (Finset.mem_erase.mp (hTu h)).1 rfl
          exact ⟨T, ⟨Finset.subset_erase.mpr ⟨(Finset.insert_subset_iff.mp hTE).2, hvT⟩, hT3⟩,
            rfl⟩
        · rintro ⟨T, ⟨hTE, hT3⟩, rfl⟩
          have hvT : v ∉ T := fun h ↦ (Finset.mem_erase.mp (hTE h)).1 rfl
          refine ⟨⟨T, ⟨fun x hx ↦ Finset.mem_erase.mpr
            ⟨fun h ↦ hvT (h ▸ hx), Finset.mem_univ x⟩, hT3⟩, rfl⟩,
            Finset.insert_subset_iff.mpr ⟨hv, hTE.trans (Finset.erase_subset v E)⟩⟩
      rw [hsub, Finset.card_image_of_injOn (injOn_insert v _ fun S hS h ↦
        (Finset.mem_erase.mp ((Finset.mem_powersetCard.mp hS).1 h)).1 rfl)]
      rw [Finset.card_powersetCard, Finset.card_erase_of_mem hv, hE5]
      decide
    · simp only [hv, ↓reduceIte]; rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro S hS hSE
      rcases Finset.mem_image.mp hS with ⟨T, _, rfl⟩
      exact hv (hSE (Finset.mem_insert_self v T))
  have hsum_mult : ∀ M : Multiset (Finset (Fin 9)),
      (∀ E ∈ M, (F.filter (· ⊆ E)).card = if v ∈ E then 4 else 0) →
      (M.map fun E ↦ (F.filter (· ⊆ E)).card).sum = 4 * (M.filter fun E ↦ v ∈ E).card := by
    intro M hM
    induction M using Multiset.induction_on with
    | empty => simp
    | cons E N ih =>
        have hE := hM E (Multiset.mem_cons_self E N)
        have hN := ih fun E' hE' ↦ hM E' (Multiset.mem_cons_of_mem hE')
        rw [Multiset.map_cons, Multiset.sum_cons, Multiset.filter_cons, hE, hN]
        split_ifs <;> simp; omega
  have hcov : 4 * degX (xOf C) v = ∑ S ∈ F, coverCount C S := by
    rw [degX_xOf hC.1 v, sum_coverCount_eq, hsum_mult C hterm]
  have hle : ∑ S ∈ F, coverCount C S ≤ 168 := by
    calc ∑ S ∈ F, coverCount C S
        ≤ ∑ _S ∈ F, 3 := Finset.sum_le_sum fun S hS ↦ hC.2 S (hF_four S hS)
      _ = 3 * F.card := by simp [mul_comm]
      _ = 168 := by rw [hF_card]
  omega

lemma degX_ge_35 {C : Multiset (Finset (Fin 9))}
    (hC : IsPacking 4 4 9 C) (hcard : C.card = 70) (v : Fin 9) : 35 ≤ degX (xOf C) v := by
  rw [isPacking_iff] at hC
  let F : Finset (Finset (Fin 9)) := ((Finset.univ : Finset (Fin 9)).erase v).powersetCard 4
  have hF_card : F.card = 70 := by
    simp only [F, Finset.card_powersetCard, Finset.card_erase_of_mem (Finset.mem_univ _),
      Finset.card_univ, Fintype.card_fin]
    decide
  have hF_four : ∀ S ∈ F, S.card = 4 := fun S hS ↦ (Finset.mem_powersetCard.mp hS).2
  have hterm : ∀ E ∈ C, (F.filter (· ⊆ E)).card = if v ∈ E then 1 else 5 := by
    intro E hE
    have hE5 : E.card = 5 := hC.1 E hE
    have hsub : F.filter (· ⊆ E) = (E.erase v).powersetCard 4 := by
      ext S
      simp only [Finset.mem_filter, Finset.mem_powersetCard, F]
      constructor
      · rintro ⟨⟨hSu, hS4⟩, hSE⟩
        refine ⟨Finset.subset_erase.mpr ⟨hSE, fun hv ↦ ?_⟩, hS4⟩
        exact (Finset.mem_erase.mp (hSu hv)).1 rfl
      · rintro ⟨hSE, hS4⟩
        refine ⟨⟨fun x hx ↦ Finset.mem_erase.mpr
          ⟨fun h ↦ (Finset.mem_erase.mp (hSE hx)).1 h, Finset.mem_univ x⟩, hS4⟩,
          hSE.trans (Finset.erase_subset v E)⟩
    rw [hsub, Finset.card_powersetCard]
    by_cases hv : v ∈ E
    · simp only [hv, ↓reduceIte]; rw [Finset.card_erase_of_mem hv, hE5]; decide
    · simp only [hv, ↓reduceIte]; rw [Finset.erase_eq_of_notMem hv, hE5]; decide
  have hsum_mult : ∀ M : Multiset (Finset (Fin 9)),
      (∀ E ∈ M, (F.filter (· ⊆ E)).card = if v ∈ E then 1 else 5) →
      (M.map fun E ↦ (F.filter (· ⊆ E)).card).sum +
        4 * (M.filter fun E ↦ v ∈ E).card = 5 * M.card := by
    intro M hM
    induction M using Multiset.induction_on with
    | empty => simp
    | cons E N ih =>
        have hE := hM E (Multiset.mem_cons_self E N)
        have hN := ih fun E' hE' ↦ hM E' (Multiset.mem_cons_of_mem hE')
        rw [Multiset.map_cons, Multiset.sum_cons, Multiset.filter_cons, Multiset.card_cons, hE]
        split_ifs <;> simp <;> omega
  have hcov : ∑ S ∈ F, coverCount C S + 4 * degX (xOf C) v = 350 := by
    rw [sum_coverCount_eq, degX_xOf hC.1 v]
    simpa [hcard] using hsum_mult C hterm
  have hle : ∑ S ∈ F, coverCount C S ≤ 210 := by
    calc ∑ S ∈ F, coverCount C S
        ≤ ∑ _S ∈ F, 3 := Finset.sum_le_sum fun S hS ↦ hC.2 S (hF_four S hS)
      _ = 3 * F.card := by simp [mul_comm]
      _ = 210 := by rw [hF_card]
  omega

/-! ### 2. Triple-Counting and 3-Regularity -/

/-- Number of `5`-subsets in `C` containing a given `3`-subset `T`. -/
def tripleCount (C : Multiset (Finset (Fin 9))) (T : Finset (Fin 9)) : ℕ :=
  (C.filter fun E ↦ T ⊆ E).card

private lemma sum_tripleCount_eq (C : Multiset (Finset (Fin 9))) (F : Finset (Finset (Fin 9))) :
    ∑ T ∈ F, tripleCount C T = (C.map fun E ↦ (F.filter (· ⊆ E)).card).sum := by
  induction C using Multiset.induction_on with
  | empty => simp [tripleCount]
  | cons E M ih =>
      rw [Multiset.map_cons, Multiset.sum_cons, ← ih, add_comm]
      have hstep : ∀ T ∈ F,
          tripleCount (E ::ₘ M) T = tripleCount M T + if T ⊆ E then 1 else 0 := fun T _ ↦ by
        rw [tripleCount, tripleCount, Multiset.filter_cons]
        split_ifs <;> simp
      rw [Finset.sum_congr rfl hstep, Finset.sum_add_distrib, Finset.card_filter]

private lemma sum_coverCount_insert_triple (T : Finset (Fin 9)) (hT : T.card = 3)
    {C : Multiset (Finset (Fin 9))} (hC5 : ∀ E ∈ C, E.card = 5) :
    ∑ x ∈ (Finset.univ : Finset (Fin 9)) \ T, coverCount C (insert x T) =
      2 * tripleCount C T := by
  set U := (Finset.univ : Finset (Fin 9)) \ T
  induction C using Multiset.induction_on with
  | empty => simp [coverCount_def, tripleCount]
  | cons E M ih =>
      have hE5 := hC5 E (Multiset.mem_cons_self E M)
      have hstep : ∀ x ∈ U,
          coverCount (E ::ₘ M) (insert x T) =
            coverCount M (insert x T) + if insert x T ⊆ E then 1 else 0 := fun x _ ↦ by
        rw [coverCount_def, coverCount_def, Multiset.filter_cons]
        split_ifs <;> simp
      rw [Finset.sum_congr rfl hstep, Finset.sum_add_distrib,
        ih fun F hF ↦ hC5 F (Multiset.mem_cons_of_mem hF)]
      dsimp only [tripleCount]; rw [Multiset.filter_cons]
      have hcard_f : (U.filter fun x ↦ insert x T ⊆ E).card = if T ⊆ E then 2 else 0 := by
        by_cases hTE : T ⊆ E
        · simp only [hTE, ↓reduceIte]
          have heq : U.filter (fun x ↦ insert x T ⊆ E) = E \ T := by
            ext x
            simp only [U, Finset.mem_filter, Finset.mem_sdiff, Finset.mem_univ, true_and,
              Finset.insert_subset_iff]
            exact ⟨fun ⟨hxT, hxE, _⟩ ↦ ⟨hxE, hxT⟩, fun ⟨hxE, hxT⟩ ↦ ⟨hxT, hxE, hTE⟩⟩
          rw [heq, Finset.card_sdiff_of_subset hTE, hE5, hT]
        · simp only [hTE, ↓reduceIte]; rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
          intro x _ hx
          exact hTE ((Finset.subset_insert x T).trans hx)
      rw [← Finset.card_filter, hcard_f]
      split_ifs <;> simp; omega

private lemma tripleCount_le_nine {C : Multiset (Finset (Fin 9))} (hC : IsPacking 4 4 9 C)
    {T : Finset (Fin 9)} (hT : T.card = 3) : tripleCount C T ≤ 9 := by
  rw [isPacking_iff] at hC
  let U := (Finset.univ : Finset (Fin 9)) \ T
  have hU : U.card = 6 := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ T), Finset.card_univ, Fintype.card_fin, hT]
  have hsum : ∑ x ∈ U, coverCount C (insert x T) = 2 * tripleCount C T :=
    sum_coverCount_insert_triple T hT hC.1
  have hle : ∑ x ∈ U, coverCount C (insert x T) ≤ 18 := by
    calc ∑ x ∈ U, coverCount C (insert x T)
        ≤ ∑ _x ∈ U, 3 := Finset.sum_le_sum fun x hx ↦ by
          apply hC.2
          rw [Finset.card_insert_of_notMem (Finset.mem_sdiff.mp hx).2, hT]
      _ = 3 * U.card := by simp [mul_comm]
      _ = 18 := by rw [hU]
  omega

private lemma coverCount_eq_three_of_tripleCount_eq_nine {C : Multiset (Finset (Fin 9))}
    (hC : IsPacking 4 4 9 C) {T : Finset (Fin 9)} (hT : T.card = 3)
    (htrip : tripleCount C T = 9) {x : Fin 9} (hx : x ∉ T) :
    coverCount C (insert x T) = 3 := by
  rw [isPacking_iff] at hC
  let U := (Finset.univ : Finset (Fin 9)) \ T
  have hxU : x ∈ U := Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, hx⟩
  have hU : U.card = 6 := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ T), Finset.card_univ, Fintype.card_fin, hT]
  have hx_le : coverCount C (insert x T) ≤ 3 :=
    hC.2 _ (by rw [Finset.card_insert_of_notMem hx, hT])
  by_contra hne
  have hx_lt : coverCount C (insert x T) ≤ 2 := by omega
  have hsum : ∑ y ∈ U, coverCount C (insert y T) = 18 := by
    rw [sum_coverCount_insert_triple T hT hC.1, htrip]
  have hsplit : ∑ y ∈ U, coverCount C (insert y T) ≤ 17 := by
    rw [← Finset.add_sum_erase U _ hxU]
    have hrest : ∑ y ∈ U.erase x, coverCount C (insert y T) ≤ 15 := by
      calc ∑ y ∈ U.erase x, coverCount C (insert y T)
          ≤ ∑ _y ∈ U.erase x, 3 := Finset.sum_le_sum fun y hy ↦ by
            apply hC.2
            rw [Finset.card_insert_of_notMem (Finset.mem_sdiff.mp (Finset.erase_subset x U hy)).2,
              hT]
        _ = 3 * (U.erase x).card := by simp [mul_comm]
        _ = 15 := by rw [Finset.card_erase_of_mem hxU, hU]
    omega
  omega

lemma exists_triple_GE40 {C : Multiset (Finset (Fin 9))}
    (hC : IsPacking 4 4 9 C) (h40 : ∃ v₀ : Fin 9, 40 ≤ degX (xOf C) v₀) :
    ∃ (vmax : Fin 9) (T : Finset (Fin 9)),
      T.card = 3 ∧ vmax ∈ T ∧ tripleCount C T = 9 ∧
      ∀ v : Fin 9, degX (xOf C) v ≤ degX (xOf C) vmax := by
  rcases h40 with ⟨v₀, hv₀⟩
  rcases Finset.exists_max_image Finset.univ (degX (xOf C)) Finset.univ_nonempty with
    ⟨vmax, -, hmax⟩
  have hvmax40 : 40 ≤ degX (xOf C) vmax := hv₀.trans (hmax v₀ (Finset.mem_univ v₀))
  rw [isPacking_iff] at hC
  let G : Finset (Finset (Fin 9)) := ((Finset.univ : Finset (Fin 9)).erase vmax).powersetCard 2
  let F : Finset (Finset (Fin 9)) := G.image (insert vmax)
  have hG_nmem : ∀ S ∈ G, vmax ∉ S := fun S hS hv ↦
    (Finset.mem_erase.mp ((Finset.mem_powersetCard.mp hS).1 hv)).1 rfl
  have hF_card : F.card = 28 := by
    rw [Finset.card_image_of_injOn (injOn_insert vmax G hG_nmem)]
    simp only [G, Finset.card_powersetCard, Finset.card_erase_of_mem (Finset.mem_univ _),
      Finset.card_univ, Fintype.card_fin]
    decide
  have hterm : ∀ E ∈ C, (F.filter (· ⊆ E)).card = if vmax ∈ E then 6 else 0 := by
    intro E hE
    have hE5 := hC.1 E hE
    by_cases hv : vmax ∈ E
    · simp only [hv, ↓reduceIte]
      have hsub : F.filter (· ⊆ E) = ((E.erase vmax).powersetCard 2).image (insert vmax) := by
        ext T
        simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_powersetCard, F, G]
        constructor
        · rintro ⟨⟨S, ⟨hSu, hS2⟩, rfl⟩, hTE⟩
          have hvS : vmax ∉ S := fun h ↦ (Finset.mem_erase.mp (hSu h)).1 rfl
          exact ⟨S, ⟨Finset.subset_erase.mpr ⟨(Finset.insert_subset_iff.mp hTE).2, hvS⟩, hS2⟩,
            rfl⟩
        · rintro ⟨S, ⟨hSE, hS2⟩, rfl⟩
          have hvS : vmax ∉ S := fun h ↦ (Finset.mem_erase.mp (hSE h)).1 rfl
          refine ⟨⟨S, ⟨fun x hx ↦ Finset.mem_erase.mpr
            ⟨fun h ↦ hvS (h ▸ hx), Finset.mem_univ x⟩, hS2⟩, rfl⟩,
            Finset.insert_subset_iff.mpr ⟨hv, hSE.trans (Finset.erase_subset vmax E)⟩⟩
      rw [hsub, Finset.card_image_of_injOn (injOn_insert vmax _ fun S hS h ↦
        (Finset.mem_erase.mp ((Finset.mem_powersetCard.mp hS).1 h)).1 rfl)]
      rw [Finset.card_powersetCard, Finset.card_erase_of_mem hv, hE5]
      decide
    · simp only [hv, ↓reduceIte]; rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro T hT hTE
      rcases Finset.mem_image.mp hT with ⟨S, _, rfl⟩
      exact hv (hTE (Finset.mem_insert_self vmax S))
  have hsum_mult : ∀ M : Multiset (Finset (Fin 9)),
      (∀ E ∈ M, (F.filter (· ⊆ E)).card = if vmax ∈ E then 6 else 0) →
      (M.map fun E ↦ (F.filter (· ⊆ E)).card).sum = 6 * (M.filter fun E ↦ vmax ∈ E).card := by
    intro M hM
    induction M using Multiset.induction_on with
    | empty => simp
    | cons E N ih =>
        have hE := hM E (Multiset.mem_cons_self E N)
        have hN := ih fun E' hE' ↦ hM E' (Multiset.mem_cons_of_mem hE')
        rw [Multiset.map_cons, Multiset.sum_cons, Multiset.filter_cons, hE, hN]
        split_ifs <;> simp; omega
  have hsum_t : ∑ T ∈ F, tripleCount C T = 6 * degX (xOf C) vmax := by
    rw [sum_tripleCount_eq, degX_xOf hC.1 vmax, hsum_mult C hterm]
  have hgt : 224 < ∑ T ∈ F, tripleCount C T := by omega
  have hex : ∃ T ∈ F, 9 ≤ tripleCount C T := by
    by_contra hall
    push Not at hall
    have hle : ∑ T ∈ F, tripleCount C T ≤ 224 := by
      calc ∑ T ∈ F, tripleCount C T
          ≤ ∑ _T ∈ F, 8 := Finset.sum_le_sum fun T hT ↦ Nat.lt_succ_iff.mp (hall T hT)
        _ = 8 * F.card := by simp [mul_comm]
        _ = 224 := by rw [hF_card]
    omega
  rcases hex with ⟨T, hTF, hT9⟩
  rcases Finset.mem_image.mp hTF with ⟨S, hS, rfl⟩
  have hT3 : (insert vmax S).card = 3 := by
    rw [Finset.card_insert_of_notMem (hG_nmem S hS), (Finset.mem_powersetCard.mp hS).2]
  have hC_pack : IsPacking 4 4 9 C := (isPacking_iff 4 4 9 C).mpr hC
  have hTle := tripleCount_le_nine hC_pack hT3
  exact ⟨vmax, insert vmax S, hT3, Finset.mem_insert_self vmax S, by omega,
    fun v ↦ hmax v (Finset.mem_univ v)⟩

private lemma exists_unique_deg38 {C : Multiset (Finset (Fin 9))}
    (hC5 : ∀ E ∈ C, E.card = 5) (hcard : C.card = 70)
    (h39 : ∀ v : Fin 9, degX (xOf C) v ≤ 39) :
    ∃ w₀ : Fin 9, degX (xOf C) w₀ = 38 ∧ ∀ v : Fin 9, v ≠ w₀ → degX (xOf C) v = 39 := by
  have hsum := sum_degX_eq_350 hC5 hcard
  have hex_lt : ∃ w₀ : Fin 9, degX (xOf C) w₀ ≤ 38 := by
    by_contra hall
    push Not at hall
    have hge : 351 ≤ ∑ v : Fin 9, degX (xOf C) v := by
      calc 351 = ∑ _v : Fin 9, 39 := by simp
        _ ≤ ∑ v : Fin 9, degX (xOf C) v := Finset.sum_le_sum fun v _ ↦ hall v
    omega
  rcases hex_lt with ⟨w₀, hw₀⟩
  have hsplit : degX (xOf C) w₀ + ∑ v ∈ Finset.univ.erase w₀, degX (xOf C) v = 350 := by
    rwa [Finset.add_sum_erase _ _ (Finset.mem_univ w₀)]
  have hrest_le : ∑ v ∈ Finset.univ.erase w₀, degX (xOf C) v ≤ 312 := by
    calc ∑ v ∈ Finset.univ.erase w₀, degX (xOf C) v
        ≤ ∑ _v ∈ Finset.univ.erase w₀, 39 := Finset.sum_le_sum fun v _ ↦ h39 v
      _ = 39 * (Finset.univ.erase w₀).card := by simp [mul_comm]
      _ = 312 := by simp
  have hw₀_eq : degX (xOf C) w₀ = 38 := by omega
  refine ⟨w₀, hw₀_eq, fun v hv ↦ ?_⟩
  have hrest_eq : ∑ u ∈ Finset.univ.erase w₀, degX (xOf C) u = 312 := by omega
  have hv_mem : v ∈ Finset.univ.erase w₀ := Finset.mem_erase.mpr ⟨hv, Finset.mem_univ v⟩
  by_contra hvne
  have hv_lt : degX (xOf C) v ≤ 38 := Nat.lt_of_le_of_ne (h39 v) hvne |> Nat.lt_succ_iff.mp
  have hle' : ∑ u ∈ Finset.univ.erase w₀, degX (xOf C) u ≤ 311 := by
    rw [← Finset.add_sum_erase (Finset.univ.erase w₀) _ hv_mem]
    have hrem : ∑ u ∈ (Finset.univ.erase w₀).erase v, degX (xOf C) u ≤ 273 := by
      calc ∑ u ∈ (Finset.univ.erase w₀).erase v, degX (xOf C) u
          ≤ ∑ _u ∈ (Finset.univ.erase w₀).erase v, 39 := Finset.sum_le_sum fun u _ ↦ h39 u
        _ = 39 * ((Finset.univ.erase w₀).erase v).card := by simp [mul_comm]
        _ = 273 := by simp [Finset.card_erase_of_mem hv_mem]
    omega
  omega

lemma exists_triple_EQ39 {C : Multiset (Finset (Fin 9))}
    (hC : IsPacking 4 4 9 C) (hcard : C.card = 70)
    (h39 : ∀ v : Fin 9, degX (xOf C) v ≤ 39) :
    ∃ (w₀ : Fin 9) (T : Finset (Fin 9)),
      degX (xOf C) w₀ = 38 ∧ (∀ v : Fin 9, v ≠ w₀ → degX (xOf C) v = 39) ∧
      T.card = 3 ∧ w₀ ∉ T ∧ tripleCount C T = 9 := by
  have hC' := (isPacking_iff 4 4 9 C).mp hC
  rcases exists_unique_deg38 hC'.1 hcard h39 with ⟨w₀, hw₀38, hw₀rest⟩
  let F : Finset (Finset (Fin 9)) := ((Finset.univ : Finset (Fin 9)).erase w₀).powersetCard 3
  have hF_card : F.card = 56 := by
    simp only [F, Finset.card_powersetCard, Finset.card_erase_of_mem (Finset.mem_univ _),
      Finset.card_univ, Fintype.card_fin]
    decide
  have hterm : ∀ E ∈ C, (F.filter (· ⊆ E)).card = if w₀ ∈ E then 4 else 10 := by
    intro E hE
    have hE5 := hC'.1 E hE
    have hsub : F.filter (· ⊆ E) = (E.erase w₀).powersetCard 3 := by
      ext T
      simp only [Finset.mem_filter, Finset.mem_powersetCard, F]
      constructor
      · rintro ⟨⟨hTu, hT3⟩, hTE⟩
        exact ⟨Finset.subset_erase.mpr
          ⟨hTE, fun hw ↦ (Finset.mem_erase.mp (hTu hw)).1 rfl⟩, hT3⟩
      · rintro ⟨hTE, hT3⟩
        refine ⟨⟨fun x hx ↦ Finset.mem_erase.mpr
          ⟨fun h ↦ (Finset.mem_erase.mp (hTE hx)).1 h, Finset.mem_univ x⟩, hT3⟩,
          hTE.trans (Finset.erase_subset w₀ E)⟩
    rw [hsub, Finset.card_powersetCard]
    by_cases hw : w₀ ∈ E
    · simp only [hw, ↓reduceIte]; rw [Finset.card_erase_of_mem hw, hE5]; decide
    · simp only [hw, ↓reduceIte]; rw [Finset.erase_eq_of_notMem hw, hE5]; decide
  have hsum_mult : ∀ M : Multiset (Finset (Fin 9)),
      (∀ E ∈ M, (F.filter (· ⊆ E)).card = if w₀ ∈ E then 4 else 10) →
      (M.map fun E ↦ (F.filter (· ⊆ E)).card).sum +
        6 * (M.filter fun E ↦ w₀ ∈ E).card = 10 * M.card := by
    intro M hM
    induction M using Multiset.induction_on with
    | empty => simp
    | cons E N ih =>
        have hE := hM E (Multiset.mem_cons_self E N)
        have hN := ih fun E' hE' ↦ hM E' (Multiset.mem_cons_of_mem hE')
        rw [Multiset.map_cons, Multiset.sum_cons, Multiset.filter_cons, Multiset.card_cons, hE]
        split_ifs <;> simp <;> omega
  have hbal : ∑ T ∈ F, tripleCount C T + 6 * degX (xOf C) w₀ = 700 := by
    rw [sum_tripleCount_eq, degX_xOf hC'.1 w₀]
    simpa [hcard] using hsum_mult C hterm
  have hsum_gt : 448 < ∑ T ∈ F, tripleCount C T := by omega
  have hex : ∃ T ∈ F, 9 ≤ tripleCount C T := by
    by_contra hall
    push Not at hall
    have hle : ∑ T ∈ F, tripleCount C T ≤ 448 := by
      calc ∑ T ∈ F, tripleCount C T
          ≤ ∑ _T ∈ F, 8 := Finset.sum_le_sum fun T hT ↦ Nat.lt_succ_iff.mp (hall T hT)
        _ = 8 * F.card := by simp [mul_comm]
        _ = 448 := by rw [hF_card]
    omega
  rcases hex with ⟨T, hTF, hT9⟩
  have hT3 : T.card = 3 := (Finset.mem_powersetCard.mp hTF).2
  have hw₀T : w₀ ∉ T := fun hw ↦
    (Finset.mem_erase.mp ((Finset.mem_powersetCard.mp hTF).1 hw)).1 rfl
  have hTle := tripleCount_le_nine hC hT3
  exact ⟨w₀, T, hw₀38, hw₀rest, hT3, hw₀T, by omega⟩

/-! ### 3. Neighborhood Graph `G_T` and Pointed 3-Regular `Fin 6` Classification -/

/-- Adjacency predicate of the link graph `G_T` on `Fin 9 \ T` induced by `C`. -/
@[expose] def tAdj (C : Multiset (Finset (Fin 9))) (T : Finset (Fin 9))
    (x y : Fin 9) : Bool :=
  decide (x ≠ y ∧ x ∉ T ∧ y ∉ T ∧ insert x (insert y T) ∈ C)

lemma tAdj_iff {C : Multiset (Finset (Fin 9))} {T : Finset (Fin 9)} {x y : Fin 9} :
    tAdj C T x y = true ↔ x ≠ y ∧ x ∉ T ∧ y ∉ T ∧ insert x (insert y T) ∈ C := by
  simp [tAdj]

lemma tAdj_symm {C : Multiset (Finset (Fin 9))} {T : Finset (Fin 9)} {x y : Fin 9}
    (h : tAdj C T x y = true) : tAdj C T y x = true := by
  rw [tAdj_iff] at h ⊢
  exact ⟨h.1.symm, h.2.2.1, h.2.1, by simpa [Finset.insert_comm] using h.2.2.2⟩

lemma tAdj_degree_three {C : Multiset (Finset (Fin 9))} (hC : IsPacking 4 4 9 C)
    (hx1 : ∀ j : Fin 126, xOf C j ≤ 1) {T : Finset (Fin 9)} (hT : T.card = 3)
    (htrip : tripleCount C T = 9) {x : Fin 9} (hxT : x ∉ T) :
    (Finset.univ.filter fun y : Fin 9 ↦ tAdj C T x y = true).card = 3 := by
  have hC' := (isPacking_iff 4 4 9 C).mp hC
  have hnodup : C.Nodup := Multiset.nodup_iff_count_le_one.mpr
    (count_le_one_of_xOf_le_one hC'.1 hx1)
  let S : Finset (Fin 9) := insert x T
  have hS_card : S.card = 4 := by rw [Finset.card_insert_of_notMem hxT, hT]
  have hcov : (C.filter (S ⊆ ·)).card = 3 := by
    rw [← coverCount_def]
    exact coverCount_eq_three_of_tripleCount_eq_nine hC hT htrip hxT
  have hfnodup : (C.filter (S ⊆ ·)).Nodup := Multiset.Nodup.filter _ hnodup
  have hfin_card : (C.filter (S ⊆ ·)).toFinset.card = 3 := by
    rw [Multiset.toFinset_card_of_nodup hfnodup, hcov]
  rw [← hfin_card]
  refine Finset.card_bij (fun y _ ↦ insert x (insert y T)) ?_ ?_ ?_
  · intro y hy
    rcases tAdj_iff.mp (Finset.mem_filter.mp hy).2 with ⟨hxy, _, hyT, hmem⟩
    rw [Multiset.mem_toFinset, Multiset.mem_filter]
    refine ⟨hmem, fun z hz ↦ ?_⟩
    rcases Finset.mem_insert.mp hz with rfl | hzT
    · exact Finset.mem_insert_self _ _
    · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hzT)
  · intro y₁ hy₁ y₂ hy₂ heq
    rcases tAdj_iff.mp (Finset.mem_filter.mp hy₁).2 with ⟨hxy₁, _, hy₁T, _⟩
    rcases tAdj_iff.mp (Finset.mem_filter.mp hy₂).2 with ⟨hxy₂, _, hy₂T, _⟩
    have hmem : y₁ ∈ insert x (insert y₂ T) := by
      rw [← heq]
      exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
    rcases Finset.mem_insert.mp hmem with rfl | hmem'
    · exact absurd rfl hxy₁
    · rcases Finset.mem_insert.mp hmem' with rfl | hy₁T'
      · rfl
      · exact absurd hy₁T' hy₁T
  · intro E hE
    rw [Multiset.mem_toFinset, Multiset.mem_filter] at hE
    have hdiff : (E \ S).card = 1 := by
      rw [Finset.card_sdiff_of_subset hE.2, hC'.1 E hE.1, hS_card]
    rcases Finset.card_eq_one.mp hdiff with ⟨y, hy⟩
    have hy_in : y ∈ E \ S := by rw [hy]; exact Finset.mem_singleton_self y
    have hyE : y ∈ E := (Finset.mem_sdiff.mp hy_in).1
    have hyS : y ∉ S := (Finset.mem_sdiff.mp hy_in).2
    have hyx : x ≠ y := fun h ↦ hyS (h ▸ Finset.mem_insert_self x T)
    have hyT : y ∉ T := fun h ↦ hyS (Finset.mem_insert_of_mem h)
    have hEs : E = insert x (insert y T) := by
      ext z
      constructor
      · intro hzE
        by_cases hzS : z ∈ S
        · rcases Finset.mem_insert.mp hzS with rfl | hzT
          · exact Finset.mem_insert_self _ _
          · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hzT)
        · have hz_eq : z = y := Finset.mem_singleton.mp
            (hy ▸ Finset.mem_sdiff.mpr ⟨hzE, hzS⟩)
          exact Finset.mem_insert_of_mem (hz_eq ▸ Finset.mem_insert_self _ _)
      · intro hz
        rcases Finset.mem_insert.mp hz with hzx | hz'
        · exact hzx ▸ hE.2 (Finset.mem_insert_self x T)
        · rcases Finset.mem_insert.mp hz' with rfl | hzT
          · exact hyE
          · exact hE.2 (Finset.mem_insert_of_mem hzT)
    refine ⟨y, Finset.mem_filter.mpr ⟨Finset.mem_univ y, tAdj_iff.mpr
      ⟨hyx, hxT, hyT, hEs ▸ hE.1⟩⟩, hEs.symm⟩

/-- Boolean adjacency matrix of `K_{3,3}` on `Fin 6` with parts `{0, 1, 2}` and `{3, 4, 5}`. -/
@[expose] def adjK33 (u v : Fin 6) : Bool :=
  (u.1 < 3 && 3 ≤ v.1) || (3 ≤ u.1 && v.1 < 3)

lemma adjK33_eq (u v : Fin 6) :
    adjK33 u v = ((u.1 < 3 && 3 ≤ v.1) || (3 ≤ u.1 && v.1 < 3)) := rfl

/-- Boolean adjacency matrix of the triangular prism graph on `Fin 6`. -/
@[expose] def adjPrism (u v : Fin 6) : Bool :=
  (u != v) &&
    ((u.1 < 3 && v.1 < 3) || (3 ≤ u.1 && 3 ≤ v.1) ||
      (u.1 + 3 == v.1) || (v.1 + 3 == u.1))

lemma adjPrism_eq (u v : Fin 6) :
    adjPrism u v = ((u != v) &&
      ((u.1 < 3 && v.1 < 3) || (3 ≤ u.1 && 3 ≤ v.1) ||
        (u.1 + 3 == v.1) || (v.1 + 3 == u.1))) := rfl

private lemma fin6_cubic_k33 (adj : Fin 6 → Fin 6 → Prop)
    (hirr : ∀ u : Fin 6, ¬ adj u u) (hsym : ∀ u v : Fin 6, adj u v → adj v u)
    {z a₀ a₁ a₂ m₀ m₁ : Fin 6}
    (ha01 : a₀ ≠ a₁) (ha02 : a₀ ≠ a₂) (ha12 : a₁ ≠ a₂)
    (hm01 : m₀ ≠ m₁)
    (hza₀ : z ≠ a₀) (hza₁ : z ≠ a₁) (hza₂ : z ≠ a₂)
    (hm₀_ne : m₀ ≠ z ∧ m₀ ≠ a₀ ∧ m₀ ≠ a₁ ∧ m₀ ≠ a₂ ∧ ¬ adj z m₀)
    (hm₁_ne : m₁ ≠ z ∧ m₁ ≠ a₀ ∧ m₁ ≠ a₁ ∧ m₁ ≠ a₂ ∧ ¬ adj z m₁)
    (hm_edge : ¬ adj m₀ m₁)
    (hadj_za₀ : adj z a₀) (hadj_za₁ : adj z a₁) (hadj_za₂ : adj z a₂)
    (hadj_m₀a : ∀ a ∈ ({a₀, a₁, a₂} : Finset (Fin 6)), adj m₀ a)
    (hadj_m₁a : ∀ a ∈ ({a₀, a₁, a₂} : Finset (Fin 6)), adj m₁ a)
    (hn_aa : ∀ a ∈ ({a₀, a₁, a₂} : Finset (Fin 6)),
      ∀ b ∈ ({a₀, a₁, a₂} : Finset (Fin 6)), ¬ adj a b) :
    ∃ σ : Equiv.Perm (Fin 6), σ 5 = z ∧
      ∀ u v : Fin 6, adj (σ u) (σ v) ↔ adjK33 u v = true := by
  let A : Fin 3 → Fin 6 := ![a₀, a₁, a₂]
  let B : Fin 3 → Fin 6 := ![m₀, m₁, z]
  have hAmem : ∀ i : Fin 3, A i ∈ ({a₀, a₁, a₂} : Finset (Fin 6)) := fun i ↦ by
    fin_cases i <;> simp [A]
  have hAinj : Function.Injective A := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> dsimp [A] at hij
    all_goals
      first
      | rfl
      | exact absurd hij ha01
      | exact absurd hij ha01.symm
      | exact absurd hij ha02
      | exact absurd hij ha02.symm
      | exact absurd hij ha12
      | exact absurd hij ha12.symm
  have hBinj : Function.Injective B := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> dsimp [B] at hij
    all_goals
      first
      | rfl
      | exact absurd hij hm01
      | exact absurd hij hm01.symm
      | exact absurd hij hm₀_ne.1
      | exact absurd hij hm₀_ne.1.symm
      | exact absurd hij hm₁_ne.1
      | exact absurd hij hm₁_ne.1.symm
  have hAB : ∀ i j : Fin 3, A i ≠ B j := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> dsimp [A, B] at hij
    all_goals
      first
      | exact absurd hij hm₀_ne.2.1.symm
      | exact absurd hij hm₀_ne.2.2.1.symm
      | exact absurd hij hm₀_ne.2.2.2.1.symm
      | exact absurd hij hm₁_ne.2.1.symm
      | exact absurd hij hm₁_ne.2.2.1.symm
      | exact absurd hij hm₁_ne.2.2.2.1.symm
      | exact absurd hij hza₀.symm
      | exact absurd hij hza₁.symm
      | exact absurd hij hza₂.symm
  have hBB : ∀ i j : Fin 3, ¬ adj (B i) (B j) := fun i j ↦ by
    fin_cases i <;> fin_cases j <;> dsimp [B]
    · exact hirr m₀
    · exact hm_edge
    · exact fun h ↦ hm₀_ne.2.2.2.2 (hsym _ _ h)
    · exact fun h ↦ hm_edge (hsym _ _ h)
    · exact hirr m₁
    · exact fun h ↦ hm₁_ne.2.2.2.2 (hsym _ _ h)
    · exact hm₀_ne.2.2.2.2
    · exact hm₁_ne.2.2.2.2
    · exact hirr z
  have hBA : ∀ j i : Fin 3, adj (B j) (A i) := fun j i ↦ by
    fin_cases j
    · exact hadj_m₀a (A i) (hAmem i)
    · exact hadj_m₁a (A i) (hAmem i)
    · fin_cases i <;> simp [B, A, hadj_za₀, hadj_za₁, hadj_za₂]
  let f : Fin 6 → Fin 6 := fun u ↦ if h : u.1 < 3 then A ⟨u.1, h⟩ else B ⟨u.1 - 3, by omega⟩
  have hf_inj : Function.Injective f := fun u v huv ↦ by
    by_cases hu : u.1 < 3 <;> by_cases hv : v.1 < 3
    · simp only [f, hu, hv, ↓reduceDIte] at huv
      have := Fin.ext_iff.mp (hAinj huv)
      exact Fin.ext this
    · simp only [f, hu, hv, ↓reduceDIte] at huv
      exact absurd huv (hAB _ _)
    · simp only [f, hu, hv, ↓reduceDIte] at huv
      exact absurd huv.symm (hAB _ _)
    · simp only [f, hu, hv, ↓reduceDIte] at huv
      have := Fin.ext_iff.mp (hBinj huv)
      dsimp at this
      exact Fin.ext (by omega)
  let σ : Equiv.Perm (Fin 6) := Equiv.ofBijective f (Finite.injective_iff_bijective.mp hf_inj)
  have hσ5 : σ 5 = z := rfl
  refine ⟨σ, hσ5, fun u v ↦ ?_⟩
  change adj (f u) (f v) ↔ adjK33 u v = true
  by_cases hu : u.1 < 3 <;> by_cases hv : v.1 < 3
  · simp only [f, hu, hv, ↓reduceDIte, adjK33, Bool.or_eq_true, Bool.and_eq_true,
      decide_eq_true_eq]
    exact iff_of_false (hn_aa _ (hAmem _) _ (hAmem _)) (by simp; omega)
  · simp only [f, hu, hv, ↓reduceDIte, adjK33, Bool.or_eq_true, Bool.and_eq_true,
      decide_eq_true_eq]
    exact iff_of_true (hsym _ _ (hBA _ _)) (by simp; omega)
  · simp only [f, hu, hv, ↓reduceDIte, adjK33, Bool.or_eq_true, Bool.and_eq_true,
      decide_eq_true_eq]
    exact iff_of_true (hBA _ _) (by simp; omega)
  · simp only [f, hu, hv, ↓reduceDIte, adjK33, Bool.or_eq_true, Bool.and_eq_true,
      decide_eq_true_eq]
    exact iff_of_false (hBB _ _) (by simp)

lemma fin6_cubic_classify (adj : Fin 6 → Fin 6 → Prop) [DecidableRel adj]
    (hirr : ∀ u : Fin 6, ¬ adj u u) (hsym : ∀ u v : Fin 6, adj u v → adj v u)
    (hdeg : ∀ u : Fin 6, (Finset.univ.filter (adj u)).card = 3) (z : Fin 6) :
    (∃ σ : Equiv.Perm (Fin 6), σ 5 = z ∧
      ∀ u v : Fin 6, adj (σ u) (σ v) ↔ adjK33 u v = true) ∨
    (∃ σ : Equiv.Perm (Fin 6), σ 5 = z ∧
      ∀ u v : Fin 6, adj (σ u) (σ v) ↔ adjPrism u v = true) := by
  let N : Fin 6 → Finset (Fin 6) := fun u ↦ Finset.univ.filter (adj u)
  have hN_card : ∀ u : Fin 6, (N u).card = 3 := hdeg
  have hmemN : ∀ {u v : Fin 6}, v ∈ N u ↔ adj u v := fun {u v} ↦ by
    simp [N]
  rcases Finset.card_eq_three.mp (hN_card z) with ⟨a₀, a₁, a₂, ha01, ha02, ha12, hNz⟩
  have ha₀N : a₀ ∈ N z := by rw [hNz]; simp
  have ha₁N : a₁ ∈ N z := by rw [hNz]; simp
  have ha₂N : a₂ ∈ N z := by rw [hNz]; simp
  have hza₀ : z ≠ a₀ := fun h ↦ hirr z (hmemN.mp (h ▸ ha₀N))
  have hza₁ : z ≠ a₁ := fun h ↦ hirr z (hmemN.mp (h ▸ ha₁N))
  have hza₂ : z ≠ a₂ := fun h ↦ hirr z (hmemN.mp (h ▸ ha₂N))
  have hNz_sub : N z ⊆ Finset.univ.erase z := by
    intro w hw
    exact Finset.mem_erase.mpr ⟨fun h ↦ by rw [h] at hw; exact hirr z (hmemN.mp hw),
      Finset.mem_univ w⟩
  let M : Finset (Fin 6) := (Finset.univ.erase z) \ N z
  have hM_card : M.card = 2 := by
    rw [Finset.card_sdiff_of_subset hNz_sub, Finset.card_erase_of_mem (Finset.mem_univ z),
      Finset.card_univ, Fintype.card_fin, hN_card z]
  rcases Finset.card_eq_two.mp hM_card with ⟨m₀, m₁, hm01, hM⟩
  have hm_prop : ∀ m ∈ ({m₀, m₁} : Finset (Fin 6)),
      m ≠ z ∧ m ≠ a₀ ∧ m ≠ a₁ ∧ m ≠ a₂ ∧ ¬ adj z m := by
    intro m hm
    have hmM : m ∈ M := hM ▸ hm
    have hm1 := Finset.mem_sdiff.mp hmM
    have hmz := (Finset.mem_erase.mp hm1.1).1
    have hmNz : m ∉ ({a₀, a₁, a₂} : Finset (Fin 6)) := hNz ▸ hm1.2
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hmNz
    exact ⟨hmz, hmNz.1, hmNz.2.1, hmNz.2.2, fun h ↦ hm1.2 (hmemN.mpr h)⟩
  have hm₀p := hm_prop m₀ (by simp)
  have hm₁p := hm_prop m₁ (by simp)
  have hcover : ∀ x : Fin 6, x = z ∨ x = a₀ ∨ x = a₁ ∨ x = a₂ ∨ x = m₀ ∨ x = m₁ := by
    intro x
    by_cases hxz : x = z
    · exact Or.inl hxz
    · by_cases hxNz : x ∈ N z
      · rw [hNz] at hxNz
        simp only [Finset.mem_insert, Finset.mem_singleton] at hxNz
        rcases hxNz with rfl | rfl | rfl <;> tauto
      · have hxM : x ∈ M := Finset.mem_sdiff.mpr ⟨Finset.mem_erase.mpr ⟨hxz, Finset.mem_univ x⟩,
          hxNz⟩
        rw [hM] at hxM
        simp only [Finset.mem_insert, Finset.mem_singleton] at hxM
        rcases hxM with rfl | rfl <;> tauto
  have hza : ∀ a ∈ N z, adj z a := fun _ ha ↦ hmemN.mp ha
  have hadj_za₀ : adj z a₀ := hza a₀ (by rw [hNz]; simp)
  have hadj_za₁ : adj z a₁ := hza a₁ (by rw [hNz]; simp)
  have hadj_za₂ : adj z a₂ := hza a₂ (by rw [hNz]; simp)
  by_cases hm_edge : adj m₀ m₁
  · right
    have hNm₀_sub : N m₀ ⊆ {m₁, a₀, a₁, a₂} := by
      intro x hx
      have hadj : adj m₀ x := hmemN.mp hx
      rcases hcover x with rfl | rfl | rfl | rfl | hxm₀ | rfl
      · exact absurd (hsym _ _ hadj) hm₀p.2.2.2.2
      · simp
      · simp
      · simp
      · rw [hxm₀] at hadj; exact absurd hadj (hirr m₀)
      · simp
    have hNm₀_nz : (N z ∩ N m₀).card = 2 := by
      have heq : N z ∩ N m₀ = (N m₀).erase m₁ := by
        ext x
        simp only [Finset.mem_inter, Finset.mem_erase]
        constructor
        · rintro ⟨hxz, hxm⟩
          exact ⟨fun h ↦ hm₁p.2.2.2.2 (hmemN.mp (h ▸ hxz)), hxm⟩
        · rintro ⟨hxm₁, hxm⟩
          have hsub := hNm₀_sub hxm
          simp only [Finset.mem_insert, Finset.mem_singleton] at hsub
          rcases hsub with rfl | rfl | rfl | rfl
          · exact absurd rfl hxm₁
          · exact ⟨by rw [hNz]; simp, hxm⟩
          · exact ⟨by rw [hNz]; simp, hxm⟩
          · exact ⟨by rw [hNz]; simp, hxm⟩
      rw [heq, Finset.card_erase_of_mem (hmemN.mpr hm_edge), hN_card m₀]
    have hNm₁_sub : N m₁ ⊆ {m₀, a₀, a₁, a₂} := by
      intro x hx
      have hadj : adj m₁ x := hmemN.mp hx
      rcases hcover x with rfl | rfl | rfl | rfl | rfl | hxm₁
      · exact absurd (hsym _ _ hadj) hm₁p.2.2.2.2
      · simp
      · simp
      · simp
      · simp
      · rw [hxm₁] at hadj; exact absurd hadj (hirr m₁)
    have hNm₁_nz : (N z ∩ N m₁).card = 2 := by
      have heq : N z ∩ N m₁ = (N m₁).erase m₀ := by
        ext x
        simp only [Finset.mem_inter, Finset.mem_erase]
        constructor
        · rintro ⟨hxz, hxm⟩
          exact ⟨fun h ↦ hm₀p.2.2.2.2 (hmemN.mp (h ▸ hxz)), hxm⟩
        · rintro ⟨hxm₀, hxm⟩
          have hsub := hNm₁_sub hxm
          simp only [Finset.mem_insert, Finset.mem_singleton] at hsub
          rcases hsub with rfl | rfl | rfl | rfl
          · exact absurd rfl hxm₀
          · exact ⟨by rw [hNz]; simp, hxm⟩
          · exact ⟨by rw [hNz]; simp, hxm⟩
          · exact ⟨by rw [hNz]; simp, hxm⟩
      rw [heq, Finset.card_erase_of_mem (hmemN.mpr (hsym _ _ hm_edge)), hN_card m₁]
    have hm₀_non : ((N z).filter fun a ↦ ¬ adj m₀ a).card = 1 := by
      have htot := Finset.card_filter_add_card_filter_not (s := N z) (p := fun a ↦ adj m₀ a)
      have heq : (N z).filter (adj m₀) = N z ∩ N m₀ := by
        ext x; simp [Finset.mem_inter, hmemN]
      rw [heq, hNm₀_nz, hN_card z] at htot
      omega
    rcases Finset.card_eq_one.mp hm₀_non with ⟨x₁, hx₁_eq⟩
    have hx₁_mem : x₁ ∈ (N z).filter fun a ↦ ¬ adj m₀ a := by
      rw [hx₁_eq]; exact Finset.mem_singleton_self x₁
    have hx₁_Nz : x₁ ∈ N z := (Finset.mem_filter.mp hx₁_mem).1
    have hn_m₀x₁ : ¬ adj m₀ x₁ := (Finset.mem_filter.mp hx₁_mem).2
    have hadj_m₀_rest : ∀ y ∈ (N z).erase x₁, adj m₀ y := by
      intro y hy
      by_contra hnay
      have hy_mem : y ∈ (N z).filter fun a ↦ ¬ adj m₀ a :=
        Finset.mem_filter.mpr ⟨(Finset.mem_erase.mp hy).2, hnay⟩
      rw [hx₁_eq, Finset.mem_singleton] at hy_mem
      exact (Finset.mem_erase.mp hy).1 hy_mem
    have hadj_m₁x₁ : adj m₁ x₁ := by
      by_contra hn_m₁x₁
      have hNx₁_sub : N x₁ ⊆ insert z ((N z).erase x₁) := by
        intro u hu
        have hadj : adj x₁ u := hmemN.mp hu
        by_cases huz : u = z
        · subst huz; exact Finset.mem_insert_self _ _
        · by_cases huNz : u ∈ N z
          · exact Finset.mem_insert_of_mem
              (Finset.mem_erase.mpr ⟨fun h ↦ hirr x₁ (h ▸ hadj), huNz⟩)
          · have huM : u ∈ M := Finset.mem_sdiff.mpr
              ⟨Finset.mem_erase.mpr ⟨huz, Finset.mem_univ u⟩, huNz⟩
            rw [hM] at huM
            simp only [Finset.mem_insert, Finset.mem_singleton] at huM
            rcases huM with rfl | rfl
            · exact absurd (hsym _ _ hadj) hn_m₀x₁
            · exact absurd (hsym _ _ hadj) hn_m₁x₁
      have hz_nmem : z ∉ (N z).erase x₁ := fun h ↦
        hirr z (hmemN.mp (Finset.erase_subset _ _ h))
      have hsub_card : (insert z ((N z).erase x₁)).card = 3 := by
        rw [Finset.card_insert_of_notMem hz_nmem, Finset.card_erase_of_mem hx₁_Nz, hN_card z]
      have hNx₁_eq : N x₁ = insert z ((N z).erase x₁) :=
        Finset.eq_of_subset_of_card_le hNx₁_sub (by rw [hsub_card, hN_card x₁])
      have hdisj : ((N z).erase x₁ ∩ N m₁).Nonempty := by
        by_contra hemp
        rw [Finset.not_nonempty_iff_eq_empty] at hemp
        have hsub' : N z ∩ N m₁ ⊆ {x₁} := by
          intro y hy
          rw [Finset.mem_inter] at hy
          by_contra hyx₁
          rw [Finset.mem_singleton] at hyx₁
          have hmem : y ∈ (N z).erase x₁ ∩ N m₁ :=
            Finset.mem_inter.mpr ⟨Finset.mem_erase.mpr ⟨hyx₁, hy.1⟩, hy.2⟩
          rw [hemp] at hmem
          simp at hmem
        have hle := Finset.card_le_card hsub'
        rw [hNm₁_nz, Finset.card_singleton] at hle
        omega
      rcases hdisj with ⟨y, hy⟩
      rw [Finset.mem_inter] at hy
      have hy_er := hy.1
      have hy_m₁ := hmemN.mp hy.2
      have hy_z := hmemN.mp (Finset.erase_subset _ _ hy_er)
      have hy_m₀ := hadj_m₀_rest y hy_er
      have hy_x₁ : adj x₁ y := hmemN.mp (by rw [hNx₁_eq]; exact Finset.mem_insert_of_mem hy_er)
      have hy_four : {z, m₀, m₁, x₁} ⊆ N y := by
        intro w hw
        simp only [Finset.mem_insert, Finset.mem_singleton] at hw
        rcases hw with rfl | rfl | rfl | rfl
        · exact hmemN.mpr (hsym _ _ hy_z)
        · exact hmemN.mpr (hsym _ _ hy_m₀)
        · exact hmemN.mpr (hsym _ _ hy_m₁)
        · exact hmemN.mpr (hsym _ _ hy_x₁)
      have hx₁m₀ : x₁ ≠ m₀ := fun h ↦ hm₀p.2.2.2.2 (hmemN.mp (h ▸ hx₁_Nz))
      have hx₁m₁ : x₁ ≠ m₁ := fun h ↦ hm₁p.2.2.2.2 (hmemN.mp (h ▸ hx₁_Nz))
      have hzx₁ : z ≠ x₁ := fun h ↦ hirr z (hmemN.mp (h ▸ hx₁_Nz))
      have hcard4 : ({z, m₀, m₁, x₁} : Finset (Fin 6)).card = 4 := by
        rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_pair hx₁m₁.symm]
        · simp [hm01, hx₁m₀.symm]
        · simp [hm₀p.1.symm, hm₁p.1.symm, hzx₁]
      have hle := Finset.card_le_card hy_four
      rw [hcard4, hN_card y] at hle
      omega
    have hm₁_non : ((N z).filter fun a ↦ ¬ adj m₁ a).card = 1 := by
      have htot := Finset.card_filter_add_card_filter_not (s := N z) (p := fun a ↦ adj m₁ a)
      have heq : (N z).filter (adj m₁) = N z ∩ N m₁ := by
        ext x; simp [Finset.mem_inter, hmemN]
      rw [heq, hNm₁_nz, hN_card z] at htot
      omega
    rcases Finset.card_eq_one.mp hm₁_non with ⟨x₀, hx₀_eq⟩
    have hx₀_mem : x₀ ∈ (N z).filter fun a ↦ ¬ adj m₁ a := by
      rw [hx₀_eq]; exact Finset.mem_singleton_self x₀
    have hx₀_Nz : x₀ ∈ N z := (Finset.mem_filter.mp hx₀_mem).1
    have hn_m₁x₀ : ¬ adj m₁ x₀ := (Finset.mem_filter.mp hx₀_mem).2
    have hx₀₁ : x₀ ≠ x₁ := fun h ↦ hn_m₁x₀ (h ▸ hadj_m₁x₁)
    have hadj_m₀x₀ : adj m₀ x₀ := hadj_m₀_rest x₀ (Finset.mem_erase.mpr ⟨hx₀₁, hx₀_Nz⟩)
    have hx₂_card : (((N z).erase x₁).erase x₀).card = 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hx₀₁, hx₀_Nz⟩),
        Finset.card_erase_of_mem hx₁_Nz, hN_card z]
    rcases Finset.card_eq_one.mp hx₂_card with ⟨x₂, hx₂_eq⟩
    have hx₂_mem : x₂ ∈ ((N z).erase x₁).erase x₀ := by
      rw [hx₂_eq]; exact Finset.mem_singleton_self x₂
    have hx₂₀ : x₂ ≠ x₀ := (Finset.mem_erase.mp hx₂_mem).1
    have hx₂_er : x₂ ∈ (N z).erase x₁ := (Finset.mem_erase.mp hx₂_mem).2
    have hx₂₁ : x₂ ≠ x₁ := (Finset.mem_erase.mp hx₂_er).1
    have hx₂_Nz : x₂ ∈ N z := (Finset.mem_erase.mp hx₂_er).2
    have hadj_m₀x₂ : adj m₀ x₂ := hadj_m₀_rest x₂ hx₂_er
    have hadj_m₁x₂ : adj m₁ x₂ := by
      by_contra hna
      have hm : x₂ ∈ (N z).filter fun a ↦ ¬ adj m₁ a := Finset.mem_filter.mpr ⟨hx₂_Nz, hna⟩
      rw [hx₀_eq, Finset.mem_singleton] at hm
      exact hx₂₀ hm
    have hadj_zx₀ : adj z x₀ := hmemN.mp hx₀_Nz
    have hadj_zx₁ : adj z x₁ := hmemN.mp hx₁_Nz
    have hadj_zx₂ : adj z x₂ := hmemN.mp hx₂_Nz
    have hzx₀ : z ≠ x₀ := fun h ↦ hirr z (h ▸ hadj_zx₀)
    have hzx₁ : z ≠ x₁ := fun h ↦ hirr z (h ▸ hadj_zx₁)
    have hzx₂ : z ≠ x₂ := fun h ↦ hirr z (h ▸ hadj_zx₂)
    have hx₀m₀ : x₀ ≠ m₀ := fun h ↦ hm₀p.2.2.2.2 (h ▸ hadj_zx₀)
    have hx₀m₁ : x₀ ≠ m₁ := fun h ↦ hm₁p.2.2.2.2 (h ▸ hadj_zx₀)
    have hx₁m₀ : x₁ ≠ m₀ := fun h ↦ hm₀p.2.2.2.2 (h ▸ hadj_zx₁)
    have hx₁m₁ : x₁ ≠ m₁ := fun h ↦ hm₁p.2.2.2.2 (h ▸ hadj_zx₁)
    have hx₂m₀ : x₂ ≠ m₀ := fun h ↦ hm₀p.2.2.2.2 (h ▸ hadj_zx₂)
    have hx₂m₁ : x₂ ≠ m₁ := fun h ↦ hm₁p.2.2.2.2 (h ▸ hadj_zx₂)
    have hNx₂_eq : N x₂ = {z, m₀, m₁} := by
      refine (Finset.eq_of_subset_of_card_le (fun u hu ↦ ?_) ?_).symm
      · simp only [Finset.mem_insert, Finset.mem_singleton] at hu
        rcases hu with rfl | rfl | rfl
        · exact hmemN.mpr (hsym _ _ hadj_zx₂)
        · exact hmemN.mpr (hsym _ _ hadj_m₀x₂)
        · exact hmemN.mpr (hsym _ _ hadj_m₁x₂)
      · rw [hN_card x₂, Finset.card_insert_of_notMem, Finset.card_pair hm01]
        simp [hm₀p.1.symm, hm₁p.1.symm]
    have hn_x₂x₀ : ¬ adj x₂ x₀ := fun h ↦ by
      have hm := hmemN.mpr h
      rw [hNx₂_eq] at hm
      simp [hx₀m₀, hx₀m₁, hzx₀.symm] at hm
    have hn_x₂x₁ : ¬ adj x₂ x₁ := fun h ↦ by
      have hm := hmemN.mpr h
      rw [hNx₂_eq] at hm
      simp [hx₁m₀, hx₁m₁, hzx₁.symm] at hm
    have hn_x₂z : ¬ adj z m₀ := hm₀p.2.2.2.2
    have hNx₀_sub : N x₀ ⊆ {z, m₀, x₁} := by
      intro u hu
      have hadj := hmemN.mp hu
      have hNz_eq : N z = {x₀, x₁, x₂} := by
        refine (Finset.eq_of_subset_of_card_le (fun w hw ↦ ?_) ?_).symm
        · simp only [Finset.mem_insert, Finset.mem_singleton] at hw
          rcases hw with rfl | rfl | rfl <;> assumption
        · rw [hN_card z, Finset.card_insert_of_notMem, Finset.card_pair hx₂₁.symm]
          simp [hx₀₁, hx₂₀.symm]
      have hcov' : ∀ w : Fin 6, w = z ∨ w = x₀ ∨ w = x₁ ∨ w = x₂ ∨ w = m₀ ∨ w = m₁ := by
        intro w
        by_cases hwz : w = z
        · exact Or.inl hwz
        · by_cases hwNz : w ∈ N z
          · rw [hNz_eq] at hwNz
            simp only [Finset.mem_insert, Finset.mem_singleton] at hwNz
            rcases hwNz with rfl | rfl | rfl <;> tauto
          · have hwM : w ∈ M := Finset.mem_sdiff.mpr
              ⟨Finset.mem_erase.mpr ⟨hwz, Finset.mem_univ w⟩, hwNz⟩
            rw [hM] at hwM
            simp only [Finset.mem_insert, Finset.mem_singleton] at hwM
            rcases hwM with rfl | rfl <;> tauto
      rcases hcov' u with rfl | hux₀ | rfl | rfl | rfl | rfl
      · simp
      · rw [hux₀] at hadj; exact absurd hadj (hirr x₀)
      · simp
      · exact absurd (hsym _ _ hadj) hn_x₂x₀
      · simp
      · exact absurd (hsym _ _ hadj) hn_m₁x₀
    have hNx₀_eq : N x₀ = {z, m₀, x₁} := by
      refine Finset.eq_of_subset_of_card_le hNx₀_sub ?_
      rw [hN_card x₀]
      exact Finset.card_le_three
    have hadj_x₀x₁ : adj x₀ x₁ := by
      by_contra hna
      have hsub' : N x₀ ⊆ {z, m₀} := by
        intro u hu
        have := hNx₀_sub hu
        simp only [Finset.mem_insert, Finset.mem_singleton] at this ⊢
        rcases this with rfl | rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr rfl
        · exact absurd (hmemN.mp hu) hna
      have hle := Finset.card_le_card hsub'
      rw [hN_card x₀] at hle
      have hc2 : ({z, m₀} : Finset (Fin 6)).card ≤ 2 := Finset.card_le_two
      omega
    let f : Fin 6 → Fin 6 := ![m₀, m₁, x₂, x₀, x₁, z]
    have hf_inj : Function.Injective f := by
      intro u v huv
      fin_cases u <;> fin_cases v <;> dsimp [f] at huv
      all_goals
        first
        | rfl
        | exact absurd huv hm01
        | exact absurd huv hm01.symm
        | exact absurd huv hx₂m₀.symm
        | exact absurd huv hx₂m₀
        | exact absurd huv hx₀m₀.symm
        | exact absurd huv hx₀m₀
        | exact absurd huv hx₁m₀.symm
        | exact absurd huv hx₁m₀
        | exact absurd huv hm₀p.1
        | exact absurd huv hm₀p.1.symm
        | exact absurd huv hx₂m₁.symm
        | exact absurd huv hx₂m₁
        | exact absurd huv hx₀m₁.symm
        | exact absurd huv hx₀m₁
        | exact absurd huv hx₁m₁.symm
        | exact absurd huv hx₁m₁
        | exact absurd huv hm₁p.1
        | exact absurd huv hm₁p.1.symm
        | exact absurd huv hx₂₀
        | exact absurd huv hx₂₀.symm
        | exact absurd huv hx₂₁
        | exact absurd huv hx₂₁.symm
        | exact absurd huv hzx₂.symm
        | exact absurd huv hzx₂
        | exact absurd huv hx₀₁
        | exact absurd huv hx₀₁.symm
        | exact absurd huv hzx₀.symm
        | exact absurd huv hzx₀
        | exact absurd huv hzx₁.symm
        | exact absurd huv hzx₁
    let σ : Equiv.Perm (Fin 6) := Equiv.ofBijective f (Finite.injective_iff_bijective.mp hf_inj)
    refine ⟨σ, rfl, fun u v ↦ ?_⟩
    fin_cases u <;> fin_cases v <;> dsimp [σ, f]
    all_goals
      first
      | (rw [iff_true_right (by decide)]; first
        | exact hm_edge
        | exact hsym _ _ hm_edge
        | exact hadj_m₀x₂
        | exact hsym _ _ hadj_m₀x₂
        | exact hadj_m₁x₂
        | exact hsym _ _ hadj_m₁x₂
        | exact hadj_m₀x₀
        | exact hsym _ _ hadj_m₀x₀
        | exact hadj_m₁x₁
        | exact hsym _ _ hadj_m₁x₁
        | exact hadj_zx₂
        | exact hsym _ _ hadj_zx₂
        | exact hadj_x₀x₁
        | exact hsym _ _ hadj_x₀x₁
        | exact hadj_zx₀
        | exact hsym _ _ hadj_zx₀
        | exact hadj_zx₁
        | exact hsym _ _ hadj_zx₁)
      | (rw [iff_false_right (by decide)]; first
        | exact hirr _
        | exact hn_m₀x₁
        | exact fun h ↦ hn_m₀x₁ (hsym _ _ h)
        | exact hn_m₁x₀
        | exact fun h ↦ hn_m₁x₀ (hsym _ _ h)
        | exact hm₀p.2.2.2.2
        | exact fun h ↦ hm₀p.2.2.2.2 (hsym _ _ h)
        | exact hm₁p.2.2.2.2
        | exact fun h ↦ hm₁p.2.2.2.2 (hsym _ _ h)
        | exact hn_x₂x₀
        | exact fun h ↦ hn_x₂x₀ (hsym _ _ h)
        | exact hn_x₂x₁
        | exact fun h ↦ hn_x₂x₁ (hsym _ _ h))
  · left
    have hNm₀_sub : N m₀ ⊆ {a₀, a₁, a₂} := by
      intro x hx
      have hadj := hmemN.mp hx
      rcases hcover x with rfl | rfl | rfl | rfl | hxm₀ | rfl
      · exact absurd (hsym _ _ hadj) hm₀p.2.2.2.2
      · simp
      · simp
      · simp
      · rw [hxm₀] at hadj; exact absurd hadj (hirr m₀)
      · exact absurd hadj hm_edge
    have hNm₀_eq : N m₀ = {a₀, a₁, a₂} := by
      refine Finset.eq_of_subset_of_card_le hNm₀_sub ?_
      rw [hN_card m₀, Finset.card_insert_of_notMem, Finset.card_pair ha12]
      simp [ha01, ha02]
    have hNm₁_sub : N m₁ ⊆ {a₀, a₁, a₂} := by
      intro x hx
      have hadj := hmemN.mp hx
      rcases hcover x with rfl | rfl | rfl | rfl | rfl | hxm₁
      · exact absurd (hsym _ _ hadj) hm₁p.2.2.2.2
      · simp
      · simp
      · simp
      · exact absurd (hsym _ _ hadj) hm_edge
      · rw [hxm₁] at hadj; exact absurd hadj (hirr m₁)
    have hNm₁_eq : N m₁ = {a₀, a₁, a₂} := by
      refine Finset.eq_of_subset_of_card_le hNm₁_sub ?_
      rw [hN_card m₁, Finset.card_insert_of_notMem, Finset.card_pair ha12]
      simp [ha01, ha02]
    have hadj_m₀a : ∀ a ∈ ({a₀, a₁, a₂} : Finset (Fin 6)), adj m₀ a := fun a ha ↦
      hmemN.mp (hNm₀_eq.symm ▸ ha)
    have hadj_m₁a : ∀ a ∈ ({a₀, a₁, a₂} : Finset (Fin 6)), adj m₁ a := fun a ha ↦
      hmemN.mp (hNm₁_eq.symm ▸ ha)
    have hNa_eq : ∀ a ∈ ({a₀, a₁, a₂} : Finset (Fin 6)), N a = {z, m₀, m₁} := fun a ha ↦ by
      refine (Finset.eq_of_subset_of_card_le (fun u hu ↦ ?_) ?_).symm
      · simp only [Finset.mem_insert, Finset.mem_singleton] at hu
        rcases hu with rfl | rfl | rfl
        · exact hmemN.mpr (hsym _ _ (hza a (hNz.symm ▸ ha)))
        · exact hmemN.mpr (hsym _ _ (hadj_m₀a a ha))
        · exact hmemN.mpr (hsym _ _ (hadj_m₁a a ha))
      · rw [hN_card a, Finset.card_insert_of_notMem, Finset.card_pair hm01]
        simp [hm₀p.1.symm, hm₁p.1.symm]
    have hn_aa : ∀ a ∈ ({a₀, a₁, a₂} : Finset (Fin 6)),
        ∀ b ∈ ({a₀, a₁, a₂} : Finset (Fin 6)), ¬ adj a b := fun a ha b hb h ↦ by
      have hm := hmemN.mpr h
      rw [hNa_eq a ha] at hm
      simp only [Finset.mem_insert, Finset.mem_singleton] at hm
      rcases hm with hbz | rfl | rfl
      · exact absurd (hNz.symm ▸ (hbz ▸ hb)) (fun hc ↦ hirr z (hmemN.mp hc))
      · exact absurd hb (by simp [hm₀p.2.1, hm₀p.2.2.1, hm₀p.2.2.2.1])
      · exact absurd hb (by simp [hm₁p.2.1, hm₁p.2.2.1, hm₁p.2.2.2.1])
    exact fin6_cubic_k33 adj hirr hsym ha01 ha02 ha12 hm01 hza₀ hza₁ hza₂
      hm₀p hm₁p hm_edge hadj_za₀ hadj_za₁ hadj_za₂ hadj_m₀a hadj_m₁a hn_aa

lemma tripleCount_mapPacking (g : Equiv.Perm (Fin 9)) (C : Multiset (Finset (Fin 9)))
    (T : Finset (Fin 9)) :
    tripleCount (mapPacking g C) (T.map g.toEmbedding) = tripleCount C T := by
  simp only [tripleCount, mapPacking_eq, Multiset.filter_map, Multiset.card_map]
  congr 1
  refine Multiset.filter_congr fun E _ ↦ ?_
  simp only [Function.comp_def]
  constructor <;> intro h x hx
  · obtain ⟨y, hy, hyx⟩ := Finset.mem_map.mp (h (Finset.mem_map_of_mem g.toEmbedding hx))
    exact (g.injective hyx) ▸ hy
  · obtain ⟨y, hy, rfl⟩ := Finset.mem_map.mp hx
    exact Finset.mem_map_of_mem g.toEmbedding (h hy)

end Papers.arxiv_2203_02283
