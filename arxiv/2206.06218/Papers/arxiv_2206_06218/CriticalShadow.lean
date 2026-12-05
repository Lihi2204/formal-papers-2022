module

public import Papers.arxiv_2206_06218.Defs

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Rat.Cast.Defs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Papers.arxiv_2206_06218.CriticalShadowCases

/-!
# Critical Shadow Bound (`ν(∂ ℱ) = s + 1`) for Frankl–Kupavskii's Union Conjecture

This module completes the critical-shadow reduction (`ν(∂ ℱ) = s + 1`) in the formalization of
Hongliang Lu and Xuechun Zhang, *"A proof of Frankl-Kupavskii's conjecture on edge-union
condition"* (`arXiv:2206.06218v2`), anchored to `main.tex`:

1. **Case 3 (`r = 1`)**: `case3_critical_shadow` analyzes `∂ ℱ ⊆ shiftedMatchingGraph n (s + 1) 1`
   on `finNestedMatching n (s + 1)`, establishing the `s = 3` (`56 - 21 = 35`) and `s ≥ 4` cubic
   bounds.
2. **Case 4 (`r = 2`)**: `case4_critical_shadow` analyzes `∂ ℱ ⊆ shiftedMatchingGraph n (s + 1) 2`
   on `finOffsetNestedMatching n 3 (s - 1)`, establishing Claim 3 (`Disjoint (vertexLink ℱ 2) ℳ`)
   and the rational bound against `extremalF3` and `extremalF2`.
3. **Lemma 3.5 (`lemma_critical_shadow`)**: combines Cases 1–4 across all values of
   `r := shiftedCriticalParam (∂ ℱ)` to prove `#ℱ ≤ extremalBound n s` whenever `3 ≤ s`,
   `2 * s + 2 ≤ n`, `ℱ` is `3`-uniform and left-compressed, `HasUnionProperty s (2 * s + 1) ℱ`,
   and `setMatchingNum (∂ ℱ) = s + 1`.

## Main declarations

- `lemma_critical_shadow`: for `3 ≤ s`, `2 * s + 2 ≤ n`, and any `3`-uniform left-compressed
  family `ℱ` on `Fin n` with `HasUnionProperty s (2 * s + 1) ℱ` and
  `setMatchingNum (∂ ℱ) = s + 1`, `#ℱ ≤ extremalBound n s`.

## Source correspondence

Anchored to `main.tex` (`arXiv:2206.06218v2`):

- Section 3 (, Cases 3–4 and overall conclusion, lines 346–583):
  `lemma_critical_shadow`.
-/

public section

namespace Papers.arxiv_2206_06218

open Finset
open scoped FinsetFamily Nat

private lemma choose_two_cast_rat_c34 (m : ℕ) :
    (m.choose 2 : ℚ) = (m : ℚ) * ((m : ℚ) - 1) / 2 := by
  rcases m with _ | m
  · simp
  · have h : (m + 1).choose 2 * 2 = (m + 1) * m := by
      rw [Nat.choose_two_right, Nat.add_sub_cancel, Nat.div_mul_cancel]
      exact (Nat.even_mul_pred_self (m + 1)).two_dvd
    have hq : ((m + 1).choose 2 : ℚ) * 2 = ((m + 1 : ℕ) : ℚ) * (m : ℚ) := by exact_mod_cast h
    push_cast at hq ⊢; linarith

private lemma choose_three_cast_rat_c34 (m : ℕ) :
    (m.choose 3 : ℚ) = (m : ℚ) * ((m : ℚ) - 1) * ((m : ℚ) - 2) / 6 := by
  rcases m with _ | _ | m
  · simp
  · simp [Nat.choose_eq_zero_of_lt]
  · have h := Nat.descFactorial_eq_factorial_mul_choose (m + 2) 3
    have hdesc : (m + 2).descFactorial 3 = (m + 2) * (m + 1) * m := by
      simp [Nat.descFactorial_succ, Nat.descFactorial_zero]; ring
    rw [hdesc, show (3)! = 6 by decide] at h
    have hq : (6 : ℚ) * ((m + 2).choose 3 : ℚ) =
        ((m + 2 : ℕ) : ℚ) * ((m + 1 : ℕ) : ℚ) * (m : ℚ) := by exact_mod_cast h.symm
    push_cast at hq ⊢; linarith

/-! ### 1. Case 3: `r = 1` -/

private lemma case3_claim2 {n s : ℕ} (hs : 3 ≤ s) (hn : 2 * s + 2 ≤ n)
    {ℱ : Finset (Finset (Fin n))} (hsz : (ℱ : Set (Finset (Fin n))).Sized 3)
    (hu : HasUnionProperty s (2 * s + 1) ℱ)
    (hℳsub : finNestedMatching n (s + 1) (by omega) ⊆ ∂ ℱ) :
    let ℳ := finNestedMatching n (s + 1) (by omega)
    ∀ e₁ ∈ ℳ, ∀ e₂ ∈ ℳ, ∀ e₃ ∈ ℳ, e₁ ≠ e₂ → e₁ ≠ e₃ → e₂ ≠ e₃ →
      setMatchingNum (ℱ.filter fun f ↦ f ⊆ e₁ ∪ e₂ ∪ e₃) ≤ 1 := by
  dsimp only
  classical
  set ℳ := finNestedMatching n (s + 1) (by omega)
  have hszℳ := sized_finNestedMatching n (s + 1) (by omega)
  have hpdℳ := pairwiseDisjoint_finNestedMatching n (s + 1) (by omega)
  have hext : ∀ e ∈ ℳ, ∃ g ∈ ℱ, e ⊆ g := fun e he ↦ by
    obtain ⟨x, _, hxℱ⟩ := mem_shadow_iff_insert_mem.mp (hℳsub he)
    exact ⟨insert x e, hxℱ, subset_insert x e⟩
  choose extF hextF_mem hextF_sub using hext
  intro e₁ he₁ e₂ he₂ e₃ he₃ h12 h13 h23
  by_contra hgt
  obtain ⟨N', hN', hN'card⟩ :=
    exists_isSetMatching_card_eq_setMatchingNum (ℱ.filter fun f ↦ f ⊆ e₁ ∪ e₂ ∪ e₃)
  obtain ⟨N, hNN', hN2⟩ := exists_subset_card_eq (by omega : 2 ≤ #N')
  have hN := hN'.subset hNN'
  obtain ⟨f₁, f₂, hfne, rfl⟩ := card_eq_two.mp hN2
  obtain ⟨hf₁ℱ, hf₁sub⟩ := mem_filter.mp (hN.1 (mem_insert_self _ _))
  obtain ⟨hf₂ℱ, hf₂sub⟩ := mem_filter.mp (hN.1 (mem_insert_of_mem (mem_singleton_self _)))
  have hfdisj : Disjoint f₁ f₂ :=
    hN.2 (mem_insert_self _ _) (mem_insert_of_mem (mem_singleton_self _)) hfne
  have h6 : #(e₁ ∪ e₂ ∪ e₃) = 6 := by
    have hd12 : Disjoint e₁ e₂ := hpdℳ he₁ he₂ h12
    have hd123 : Disjoint (e₁ ∪ e₂) e₃ :=
      disjoint_union_left.mpr ⟨hpdℳ he₁ he₃ h13, hpdℳ he₂ he₃ h23⟩
    rw [card_union_of_disjoint hd123, card_union_of_disjoint hd12, hszℳ he₁, hszℳ he₂, hszℳ he₃]
  have hf12_eq : f₁ ∪ f₂ = e₁ ∪ e₂ ∪ e₃ := eq_of_subset_of_card_le (union_subset hf₁sub hf₂sub)
    (by rw [card_union_of_disjoint hfdisj, hsz hf₁ℱ, hsz hf₂ℱ, h6])
  set ℳ' := ((ℳ.erase e₁).erase e₂).erase e₃
  have hM'sub : ℳ' ⊆ ℳ := ((erase_subset _ _).trans (erase_subset _ _)).trans (erase_subset _ _)
  set M := insert f₁ (insert f₂ (ℳ'.attach.image fun e ↦ extF e.1 (hM'sub e.2)))
  have hMsub : M ⊆ ℱ := fun g hg ↦ by
    rcases mem_insert.mp hg with rfl | hg1
    · exact hf₁ℱ
    · rcases mem_insert.mp hg1 with rfl | hg2
      · exact hf₂ℱ
      · obtain ⟨e, _, rfl⟩ := mem_image.mp hg2; exact hextF_mem e.1 (hM'sub e.2)
  have hℳ'_card : #ℳ' = s - 2 := by
    rw [card_erase_of_mem (mem_erase.mpr ⟨h23.symm, mem_erase.mpr ⟨h13.symm, he₃⟩⟩),
      card_erase_of_mem (mem_erase.mpr ⟨h12.symm, he₂⟩), card_erase_of_mem he₁,
      card_finNestedMatching]; omega
  have hMcard : #M ≤ s := calc #M
    _ ≤ #(insert f₂ (ℳ'.attach.image fun e ↦ extF e.1 (hM'sub e.2))) + 1 := card_insert_le _ _
    _ ≤ #(ℳ'.attach.image fun e ↦ extF e.1 (hM'sub e.2)) + 2 :=
        Nat.add_le_add_right (card_insert_le _ _) 1
    _ ≤ #ℳ'.attach + 2 := Nat.add_le_add_right card_image_le 2
    _ = s := by rw [card_attach]; omega
  have hℳ_cover : ℳ.biUnion id ⊆ M.biUnion id := fun x hx ↦ by
    obtain ⟨e, heℳ, hxe⟩ := mem_biUnion.mp hx
    by_cases h123 : e = e₁ ∨ e = e₂ ∨ e = e₃
    · have hxu : x ∈ f₁ ∪ f₂ := hf12_eq.symm ▸ by
        rcases h123 with rfl | rfl | rfl
        · exact mem_union_left _ (mem_union_left _ hxe)
        · exact mem_union_left _ (mem_union_right _ hxe)
        · exact mem_union_right _ hxe
      rcases mem_union.mp hxu with hx1 | hx2
      · exact mem_biUnion.mpr ⟨f₁, mem_insert_self _ _, hx1⟩
      · exact mem_biUnion.mpr ⟨f₂, mem_insert_of_mem (mem_insert_self _ _), hx2⟩
    · push Not at h123
      have heM' : e ∈ ℳ' :=
        mem_erase.mpr ⟨h123.2.2, mem_erase.mpr ⟨h123.2.1, mem_erase.mpr ⟨h123.1, heℳ⟩⟩⟩
      exact mem_biUnion.mpr ⟨extF e heℳ,
        mem_insert_of_mem (mem_insert_of_mem (mem_image.mpr ⟨⟨e, heM'⟩, mem_attach _ _, rfl⟩)),
        hextF_sub e heℳ hxe⟩
  have hℳ_card : #(ℳ.biUnion id) = 2 * s + 2 := by
    rw [card_biUnion_sized_two hszℳ hpdℳ, card_finNestedMatching]; omega
  have hle := (card_le_card hℳ_cover).trans (hu.card_biUnion_le_of_subset hMsub hMcard)
  omega

private lemma case3_s_eq_three {n : ℕ} (hn : 8 ≤ n) {ℱ : Finset (Finset (Fin n))}
    (hsz : (ℱ : Set (Finset (Fin n))).Sized 3) (hlc : IsLeftCompressed ℱ)
    (hu : HasUnionProperty 3 7 ℱ) (hℱsub : ℱ ⊆ (finInitialSegment n 8).powersetCard 3)
    (hℳsub : finNestedMatching n 4 (by omega) ⊆ ∂ ℱ)
    (hFt_sub : ∃ Ft ⊆ (finInitialSegment n 8).powersetCard 3,
      Disjoint Ft ℱ ∧ 16 ≤ #Ft ∧
        ∀ f ∈ Ft, #{e ∈ finNestedMatching n 4 (by omega) | ¬ Disjoint f e} = 3) :
    #ℱ ≤ #(extremalF3 n 3) := by
  have hF3_eq : #(extremalF3 n 3) = 35 := by rw [card_extremalF3 (by omega)]; decide
  by_cases h017 : ({⟨0, by omega⟩, ⟨1, by omega⟩, ⟨7, by omega⟩} : Finset (Fin n)) ∈ ℱ
  · obtain ⟨Ft, hFt_U, hFt_disj, hFt16, hFt_hit⟩ := hFt_sub
    have h025 : ({⟨0, by omega⟩, ⟨2, by omega⟩, ⟨5, by omega⟩} : Finset (Fin n)) ∈ ℱ :=
      insert_zero_mem_of_mem_shadow (by omega) hlc
        (hℳsub (mem_finNestedMatching.mpr ⟨⟨2, by omega⟩, rfl⟩)) (by simp [Fin.ext_iff])
    have h034 : ({⟨0, by omega⟩, ⟨3, by omega⟩, ⟨4, by omega⟩} : Finset (Fin n)) ∈ ℱ :=
      insert_zero_mem_of_mem_shadow (by omega) hlc
        (hℳsub (mem_finNestedMatching.mpr ⟨⟨3, by omega⟩, rfl⟩)) (by simp [Fin.ext_iff])
    have hno_cover : ∀ g₁ g₂ g₃ : Finset (Fin n), g₁ ∈ ℱ → g₂ ∈ ℱ → g₃ ∈ ℱ →
        finInitialSegment n 8 ⊆ g₁ ∪ g₂ ∪ g₃ → False := fun g₁ g₂ g₃ h1 h2 h3 hcov ↦ by
      have hMsub : ({g₁, g₂, g₃} : Finset (Finset (Fin n))) ⊆ ℱ := fun g hg ↦ by
        simp only [mem_insert, mem_singleton] at hg; rcases hg with rfl | rfl | rfl <;> assumption
      have hMcard : #({g₁, g₂, g₃} : Finset (Finset (Fin n))) ≤ 3 :=
        (card_insert_le _ _).trans (Nat.add_le_add_right ((card_insert_le _ _).trans (by simp)) 1)
      have h8 : 8 ≤ #((({g₁, g₂, g₃} : Finset (Finset (Fin n)))).biUnion id) := by
        rw [biUnion_triple_eq, ← card_finInitialSegment_of_le hn]; exact card_le_card hcov
      have h7 := hu.card_biUnion_le_of_subset hMsub hMcard
      omega
    have h346 : ({⟨3, by omega⟩, ⟨4, by omega⟩, ⟨6, by omega⟩} : Finset (Fin n)) ∉ ℱ := fun hm ↦
      hno_cover _ _ _ h017 hm h025 fun x hx ↦ by
        have hx8 : x.val < 8 := mem_finInitialSegment.mp hx
        simp only [mem_union, mem_insert, mem_singleton, Fin.ext_iff]; omega
    have h347 : ({⟨3, by omega⟩, ⟨4, by omega⟩, ⟨7, by omega⟩} : Finset (Fin n)) ∉ ℱ :=
      notMem_of_isLeftCompressed_triple hlc (by simp [Fin.lt_def]) (by simp [Fin.lt_def])
        (by simp [Fin.lt_def]) (by simp [Fin.lt_def]) le_rfl le_rfl (by simp [Fin.le_def]) h346
    have h256 : ({⟨2, by omega⟩, ⟨5, by omega⟩, ⟨6, by omega⟩} : Finset (Fin n)) ∉ ℱ := fun hm ↦
      hno_cover _ _ _ h017 hm h034 fun x hx ↦ by
        have hx8 : x.val < 8 := mem_finInitialSegment.mp hx
        simp only [mem_union, mem_insert, mem_singleton, Fin.ext_iff]; omega
    have h257 : ({⟨2, by omega⟩, ⟨5, by omega⟩, ⟨7, by omega⟩} : Finset (Fin n)) ∉ ℱ :=
      notMem_of_isLeftCompressed_triple hlc (by simp [Fin.lt_def]) (by simp [Fin.lt_def])
        (by simp [Fin.lt_def]) (by simp [Fin.lt_def]) le_rfl le_rfl (by simp [Fin.le_def]) h256
    have hex_e0 : ∃ e₀ : Finset (Fin n),
        (e₀ = {⟨0, by omega⟩, ⟨6, by omega⟩, ⟨7, by omega⟩} ∨
          e₀ = {⟨1, by omega⟩, ⟨2, by omega⟩, ⟨5, by omega⟩}) ∧ e₀ ∉ ℱ := by
      by_cases h1 : ({⟨0, by omega⟩, ⟨6, by omega⟩, ⟨7, by omega⟩} : Finset (Fin n)) ∈ ℱ
      · refine ⟨{⟨1, by omega⟩, ⟨2, by omega⟩, ⟨5, by omega⟩}, Or.inr rfl, fun h2 ↦
          hno_cover _ _ _ h1 h2 h034 fun x hx ↦ ?_⟩
        have hx8 : x.val < 8 := mem_finInitialSegment.mp hx
        simp only [mem_union, mem_insert, mem_singleton, Fin.ext_iff]; omega
      · exact ⟨{⟨0, by omega⟩, ⟨6, by omega⟩, ⟨7, by omega⟩}, Or.inl rfl, h1⟩
    obtain ⟨e₀, he₀_eq, he₀_notℱ⟩ := hex_e0
    let emb : Fin 8 ↪o Fin n := Fin.castLEOrderEmb hn
    let M5_8 : Finset (Finset (Fin 8)) :=
      if e₀ = {⟨0, by omega⟩, ⟨6, by omega⟩, ⟨7, by omega⟩} then
        {{0, 6, 7}, {3, 4, 6}, {3, 4, 7}, {2, 5, 6}, {2, 5, 7}}
      else
        {{1, 2, 5}, {3, 4, 6}, {3, 4, 7}, {2, 5, 6}, {2, 5, 7}}
    let M5 : Finset (Finset (Fin n)) := M5_8.image (Finset.map emb.toEmbedding)
    have hM5_card : #M5 = 5 := by
      rw [card_image_of_injective _ (map_injective emb.toEmbedding)]
      dsimp only [M5_8]; split_ifs <;> decide
    have hmap3 : ∀ a b c : Fin 8, ({a, b, c} : Finset (Fin 8)).map emb.toEmbedding =
        {⟨a.val, by omega⟩, ⟨b.val, by omega⟩, ⟨c.val, by omega⟩} := fun a b c ↦ by
      ext x; simp [emb, Fin.ext_iff]
    have hM5_mem : ∀ f ∈ M5, f = e₀ ∨
        f = {⟨3, by omega⟩, ⟨4, by omega⟩, ⟨6, by omega⟩} ∨
        f = {⟨3, by omega⟩, ⟨4, by omega⟩, ⟨7, by omega⟩} ∨
        f = {⟨2, by omega⟩, ⟨5, by omega⟩, ⟨6, by omega⟩} ∨
        f = {⟨2, by omega⟩, ⟨5, by omega⟩, ⟨7, by omega⟩} := fun f hf ↦ by
      obtain ⟨g, hg, rfl⟩ := mem_image.mp hf
      dsimp only [M5_8] at hg
      split_ifs at hg with he0
      · simp only [mem_insert, mem_singleton] at hg
        rcases hg with rfl | rfl | rfl | rfl | rfl
        · exact Or.inl (he0 ▸ hmap3 0 6 7)
        · exact Or.inr (Or.inl (hmap3 3 4 6))
        · exact Or.inr (Or.inr (Or.inl (hmap3 3 4 7)))
        · exact Or.inr (Or.inr (Or.inr (Or.inl (hmap3 2 5 6))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (hmap3 2 5 7))))
      · have he0' : e₀ = {⟨1, by omega⟩, ⟨2, by omega⟩, ⟨5, by omega⟩} := he₀_eq.resolve_left he0
        simp only [mem_insert, mem_singleton] at hg
        rcases hg with rfl | rfl | rfl | rfl | rfl
        · exact Or.inl (he0' ▸ hmap3 1 2 5)
        · exact Or.inr (Or.inl (hmap3 3 4 6))
        · exact Or.inr (Or.inr (Or.inl (hmap3 3 4 7)))
        · exact Or.inr (Or.inr (Or.inr (Or.inl (hmap3 2 5 6))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (hmap3 2 5 7))))
    have hM5_U : M5 ⊆ (finInitialSegment n 8).powersetCard 3 := fun f hf ↦ by
      obtain ⟨g, hg, rfl⟩ := mem_image.mp hf
      have hg3 : #g = 3 := by
        dsimp only [M5_8] at hg
        split_ifs at hg
        · simp only [mem_insert, mem_singleton] at hg
          rcases hg with rfl | rfl | rfl | rfl | rfl <;> decide
        · simp only [mem_insert, mem_singleton] at hg
          rcases hg with rfl | rfl | rfl | rfl | rfl <;> decide
      refine mem_powersetCard.mpr ⟨fun x hx ↦ ?_, by rw [card_map, hg3]⟩
      obtain ⟨y, _, rfl⟩ := mem_map.mp hx
      exact mem_finInitialSegment.mpr y.isLt
    have hM5_disj_ℱ : Disjoint M5 ℱ := disjoint_left.mpr fun f hf ↦ by
      rcases hM5_mem f hf with rfl | rfl | rfl | rfl | rfl <;> assumption
    have hnot_in_Ft : ∀ f : Finset (Fin n), #f = 3 →
        (∃ e ∈ finNestedMatching n 4 (by omega), e ⊆ f) → f ∉ Ft :=
      fun f hf3 ⟨e, heℳ, hef⟩ hfFt ↦ by
        have hhit3 := hFt_hit f hfFt
        have hsub_hit : {e' ∈ finNestedMatching n 4 (by omega) | ¬ Disjoint f e'} ⊆
            insert e ((f \ e).biUnion fun x ↦
              {e' ∈ finNestedMatching n 4 (by omega) | x ∈ e'}) := fun e' he' ↦ by
          obtain ⟨he'ℳ, hnd⟩ := mem_filter.mp he'
          by_cases heq : e' = e
          · exact heq ▸ mem_insert_self _ _
          · obtain ⟨x, hxf, hxe'⟩ := not_disjoint_iff.mp hnd
            have hxnote : x ∉ e := fun hxe ↦
              disjoint_left.mp (pairwiseDisjoint_finNestedMatching n 4 (by omega) he'ℳ heℳ heq)
                hxe' hxe
            exact mem_insert_of_mem (mem_biUnion.mpr ⟨x, mem_sdiff.mpr ⟨hxf, hxnote⟩,
              mem_filter.mpr ⟨he'ℳ, hxe'⟩⟩)
        have hcard_each : ∀ x ∈ f \ e,
            #{e' ∈ finNestedMatching n 4 (by omega) | x ∈ e'} ≤ 1 := fun x _ ↦
          card_le_one.mpr fun e₁ he₁ e₂ he₂ ↦ by
            by_contra hne
            exact disjoint_left.mp (pairwiseDisjoint_finNestedMatching n 4 (by omega)
              (mem_filter.mp he₁).1 (mem_filter.mp he₂).1 hne) (mem_filter.mp he₁).2
              (mem_filter.mp he₂).2
        have hfe1 : #(f \ e) = 1 := by
          rw [card_sdiff_of_subset hef, hf3, sized_finNestedMatching n 4 (by omega) heℳ]
        have hle2 : #{e' ∈ finNestedMatching n 4 (by omega) | ¬ Disjoint f e'} ≤ 2 := calc
          #{e' ∈ finNestedMatching n 4 (by omega) | ¬ Disjoint f e'}
          _ ≤ #(insert e ((f \ e).biUnion fun x ↦
                {e' ∈ finNestedMatching n 4 (by omega) | x ∈ e'})) := card_le_card hsub_hit
          _ ≤ (∑ x ∈ f \ e, #{e' ∈ finNestedMatching n 4 (by omega) | x ∈ e'}) + 1 :=
              (card_insert_le _ _).trans (Nat.add_le_add_right card_biUnion_le 1)
          _ ≤ (∑ _x ∈ f \ e, 1) + 1 := Nat.add_le_add_right (sum_le_sum hcard_each) 1
          _ = 2 := by simp [hfe1]
        omega
    have hM5_disj_Ft : Disjoint M5 Ft := disjoint_left.mpr fun f hf ↦ by
      refine hnot_in_Ft f (mem_powersetCard.mp (hM5_U hf)).2 ?_
      have hsub23 : ∀ {x y z : Fin n}, ({x, y} : Finset (Fin n)) ⊆ {x, y, z} :=
        fun {x y z} w hw ↦ by
          rcases mem_insert.mp hw with rfl | hw'
          · exact mem_insert_self _ _
          · exact mem_insert_of_mem (mem_singleton.mp hw' ▸ mem_insert_self _ _)
      have hsub13 : ∀ {x y z : Fin n}, ({x, z} : Finset (Fin n)) ⊆ {x, y, z} :=
        fun {x y z} w hw ↦ by
          rcases mem_insert.mp hw with rfl | hw'
          · exact mem_insert_self _ _
          · exact mem_insert_of_mem
              (mem_insert_of_mem (mem_singleton.mp hw' ▸ mem_singleton_self _))
      have hsub23' : ∀ {x y z : Fin n}, ({y, z} : Finset (Fin n)) ⊆ {x, y, z} :=
        fun {x y z} w hw ↦ by
          rcases mem_insert.mp hw with rfl | hw'
          · exact mem_insert_of_mem (mem_insert_self _ _)
          · exact mem_insert_of_mem
              (mem_insert_of_mem (mem_singleton.mp hw' ▸ mem_singleton_self _))
      have h07 : ({⟨0, by omega⟩, ⟨7, by omega⟩} : Finset (Fin n)) ∈
          finNestedMatching n 4 (by omega) :=
        mem_finNestedMatching.mpr ⟨⟨0, by omega⟩, rfl⟩
      have h25 : ({⟨2, by omega⟩, ⟨5, by omega⟩} : Finset (Fin n)) ∈
          finNestedMatching n 4 (by omega) :=
        mem_finNestedMatching.mpr ⟨⟨2, by omega⟩, rfl⟩
      have h34 : ({⟨3, by omega⟩, ⟨4, by omega⟩} : Finset (Fin n)) ∈
          finNestedMatching n 4 (by omega) :=
        mem_finNestedMatching.mpr ⟨⟨3, by omega⟩, rfl⟩
      rcases hM5_mem f hf with rfl | rfl | rfl | rfl | rfl
      · rcases he₀_eq with rfl | rfl
        · exact ⟨_, h07, hsub13⟩
        · exact ⟨_, h25, hsub23'⟩
      · exact ⟨_, h34, hsub23⟩
      · exact ⟨_, h34, hsub23⟩
      · exact ⟨_, h25, hsub23⟩
      · exact ⟨_, h25, hsub23⟩
    have hle := card_sdiff_add_le_of_subset hℱsub (union_subset hM5_U hFt_U)
      (disjoint_union_left.mpr ⟨hM5_disj_ℱ, hFt_disj⟩)
    rw [card_union_of_disjoint hM5_disj_Ft, hM5_card, card_powersetCard,
      card_finInitialSegment_of_le hn] at hle
    have h56 : (8 : ℕ).choose 3 = 56 := by decide
    omega
  · refine card_le_card fun e he ↦ ?_
    obtain ⟨a, b, c, hab, hbc, rfl⟩ := exists_sorted_triple (hsz he)
    have hc8 : c.val < 8 := mem_finInitialSegment.mp
      ((mem_powersetCard.mp (hℱsub he)).1
        (mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _))))
    have hc7 : c.val < 7 := by
      by_contra hge
      have h1 : a.val < b.val := hab
      exact notMem_of_isLeftCompressed_triple hlc (by simp [Fin.lt_def]) (by simp [Fin.lt_def])
        hab hbc (by simp [Fin.le_def]) (by simp [Fin.le_def]; omega) (by simp [Fin.le_def]; omega)
        h017 he
    refine mem_extremalF3.mpr ⟨card_triple_of_lt_cs hab hbc, fun x hx ↦ ?_⟩
    simp only [mem_insert, mem_singleton] at hx
    have h1 : a.val < b.val := hab
    have h2 : b.val < c.val := hbc
    rcases hx with rfl | rfl | rfl <;> omega

private lemma case3_critical_shadow {n s : ℕ} (hs : 3 ≤ s) (hn : 2 * s + 2 ≤ n)
    {ℱ : Finset (Finset (Fin n))} (hsz : (ℱ : Set (Finset (Fin n))).Sized 3)
    (hlc : IsLeftCompressed ℱ) (hu : HasUnionProperty s (2 * s + 1) ℱ)
    (hshad : setMatchingNum (∂ ℱ) = s + 1) (hr1 : shiftedCriticalParam (∂ ℱ) = 1) :
    #ℱ ≤ extremalBound n s := by
  have hszS := hsz.shadow
  have hlcS := hlc.shadow
  have hsub_A : ∂ ℱ ⊆ shiftedMatchingGraph n (s + 1) 1 := by
    have h := subset_shiftedMatchingGraph_of_isLeftCompressed hszS hlcS; rwa [hshad, hr1] at h
  have hℱsub : ℱ ⊆ (finInitialSegment n (2 * s + 2)).powersetCard 3 := fun e he ↦ by
    obtain ⟨a, b, c, hab, hbc, rfl⟩ := exists_sorted_triple (hsz he)
    have hbc_A := (mem_shiftedMatchingGraph_pair_iff hbc).mp
      (hsub_A (pair_bc_mem_shadow hab hbc he))
    have h1 : a.val < b.val := hab
    exact triple_mem_powersetCard_finInitialSegment hab hbc (by rcases hbc_A with h | h <;> omega)
  generalize hℳ_def : finNestedMatching n (s + 1) (by omega) = ℳ
  have hℳsub : ℳ ⊆ ∂ ℱ := by
    rw [← hℳ_def]
    exact finNestedMatching_subset_of_isLeftCompressed hszS hlcS (by omega) (by omega)
  have hℳ_card : #ℳ = s + 1 := by rw [← hℳ_def, card_finNestedMatching]
  have hszℳ : (ℳ : Set (Finset (Fin n))).Sized 2 := by
    rw [← hℳ_def]; exact sized_finNestedMatching n (s + 1) (by omega)
  have hpdℳ : (ℳ : Set (Finset (Fin n))).PairwiseDisjoint id := by
    rw [← hℳ_def]; exact pairwiseDisjoint_finNestedMatching n (s + 1) (by omega)
  have hℳ_sub_seg : ℳ.biUnion id ⊆ finInitialSegment n (2 * s + 2) := by
    rw [← hℳ_def]
    exact biUnion_subset.mpr fun e he x hx ↦ by
      obtain ⟨i, rfl⟩ := mem_finNestedMatching.mp he
      rw [mem_finInitialSegment]
      rcases mem_insert.mp hx with rfl | hx'
      · dsimp; omega
      · rw [mem_singleton.mp hx']; dsimp; omega
  have hclaim2_raw := case3_claim2 hs hn hsz hu (hℳ_def.symm ▸ hℳsub)
  have hclaim2 : ∀ e₁ ∈ ℳ, ∀ e₂ ∈ ℳ, ∀ e₃ ∈ ℳ, e₁ ≠ e₂ → e₁ ≠ e₃ → e₂ ≠ e₃ →
      setMatchingNum (ℱ.filter fun f ↦ f ⊆ e₁ ∪ e₂ ∪ e₃) ≤ 1 := by
    rw [← hℳ_def]; exact hclaim2_raw
  obtain ⟨F_triple, _, hFt_disj, hFt_card, hFt_prop⟩ :
      ∃ F_triple, F_triple = _ ∧ Disjoint F_triple ℱ ∧ 4 * (#ℳ).choose 3 ≤ #F_triple ∧
        ∀ f ∈ F_triple, f ⊆ ℳ.biUnion id ∧ #f = 3 ∧ #{e ∈ ℳ | ¬ Disjoint f e} = 3 :=
    ⟨_, rfl, card_disjoint_biUnion_transversal hszℳ hpdℳ hclaim2⟩
  rw [hℳ_card] at hFt_card
  have hFt_U : F_triple ⊆ (finInitialSegment n (2 * s + 2)).powersetCard 3 := fun f hf ↦
    mem_powersetCard.mpr ⟨(hFt_prop f hf).1.trans hℳ_sub_seg, (hFt_prop f hf).2.1⟩
  by_cases hs3 : s = 3
  · subst hs3
    have h16 : 4 * (3 + 1).choose 3 = 16 := by decide
    exact (case3_s_eq_three hn hsz hlc hu hℱsub (hℳ_def.symm ▸ hℳsub)
      ⟨F_triple, hFt_U, hFt_disj, by omega,
        fun f hf ↦ hℳ_def ▸ (hFt_prop f hf).2.2⟩).trans
      (card_extremalF3_le_extremalBound n 3)
  · have htot := card_sdiff_add_le_of_subset hℱsub hFt_U hFt_disj
    rw [card_powersetCard, card_finInitialSegment_of_le hn] at htot
    have hle_F3 : #ℱ ≤ #(extremalF3 n s) := by
      rw [card_extremalF3 (by omega)]
      have hq : (#ℱ : ℚ) ≤ ((2 * s + 1).choose 3 : ℚ) := by
        have htot_q : (#ℱ : ℚ) + 4 * ((s + 1).choose 3 : ℚ) ≤ ((2 * s + 2).choose 3 : ℚ) := by
          have : #ℱ + 4 * (s + 1).choose 3 ≤ (2 * s + 2).choose 3 := by omega
          exact_mod_cast this
        rw [choose_three_cast_rat_c34] at htot_q ⊢
        rw [choose_three_cast_rat_c34] at htot_q
        push_cast at htot_q ⊢
        have hs4q : (4 : ℚ) ≤ (s : ℚ) := by exact_mod_cast (by omega : 4 ≤ s)
        have hdiff : ((2 * (s : ℚ) + 2) * (2 * (s : ℚ) + 2 - 1) * (2 * (s : ℚ) + 2 - 2) / 6 -
            4 * (((s : ℚ) + 1) * ((s : ℚ) + 1 - 1) * ((s : ℚ) + 1 - 2) / 6)) -
            (2 * (s : ℚ) + 1) * (2 * (s : ℚ) + 1 - 1) * (2 * (s : ℚ) + 1 - 2) / 6 =
            -(1 / 3 : ℚ) * (2 * ((s : ℚ) - 4) ^ 3 + 18 * ((s : ℚ) - 4) ^ 2 +
              43 * ((s : ℚ) - 4) + 12) := by
          ring
        nlinarith [sq_nonneg ((s : ℚ) - 4)]
      exact_mod_cast hq
    exact hle_F3.trans (card_extremalF3_le_extremalBound n s)

/-! ### 2. Case 4: `r = 2` -/

private lemma case4_claim3 {n s : ℕ} (hs : 3 ≤ s) (hn : 2 * s + 2 ≤ n)
    {ℱ : Finset (Finset (Fin n))} (hlc : IsLeftCompressed ℱ)
    (hu : HasUnionProperty s (2 * s + 1) ℱ)
    (h01 : ({⟨0, by omega⟩, ⟨1, by omega⟩, ⟨2 * s + 1, by omega⟩} : Finset (Fin n)) ∈ ℱ)
    (hℳsub : finOffsetNestedMatching n 3 (s - 1) (by omega) ⊆
      deleteVertices (∂ ℱ) (finInitialSegment n 3)) :
    Disjoint (vertexLink ℱ ⟨2, by omega⟩) (finOffsetNestedMatching n 3 (s - 1) (by omega)) := by
  set ℳ := finOffsetNestedMatching n 3 (s - 1) (by omega)
  have hszℳ := sized_finOffsetNestedMatching n 3 (s - 1) (by omega)
  have hpdℳ := pairwiseDisjoint_finOffsetNestedMatching n 3 (s - 1) (by omega)
  have hbounds : ∀ e ∈ ℳ, ∀ x ∈ e, 3 ≤ x.val ∧ x.val < 2 * s + 1 := fun e he x hx ↦ by
    obtain ⟨i, rfl⟩ := mem_finOffsetNestedMatching.mp he
    rcases mem_insert.mp hx with rfl | hx'
    · dsimp; omega
    · rw [mem_singleton.mp hx']; dsimp; omega
  rw [disjoint_left]
  intro e he_link heℳ
  obtain ⟨_, hins2⟩ := mem_vertexLink.mp he_link
  set e₀ : Finset (Fin n) := {⟨0, by omega⟩, ⟨1, by omega⟩, ⟨2 * s + 1, by omega⟩}
  set ℳ' := ℳ.erase e
  set M := insert (insert ⟨2, by omega⟩ e) (insert e₀ (ℳ'.image (insert (⟨0, by omega⟩ : Fin n))))
  have hMsub : M ⊆ ℱ := fun g hg ↦ by
    rcases mem_insert.mp hg with rfl | hg1
    · exact hins2
    · rcases mem_insert.mp hg1 with rfl | hg2
      · exact h01
      · obtain ⟨f, hf, rfl⟩ := mem_image.mp hg2
        have hfℳ : f ∈ ℳ := mem_of_mem_erase hf
        exact insert_zero_mem_of_mem_shadow (by omega) hlc
          (mem_deleteVertices.mp (hℳsub hfℳ)).1 fun h0 ↦ by
            have := (hbounds f hfℳ _ h0).1; dsimp at this; omega
  have hℳ'_card : #ℳ' = s - 2 := by
    rw [card_erase_of_mem heℳ, card_finOffsetNestedMatching]; omega
  have hMcard : #M ≤ s := calc #M
    _ ≤ #(insert e₀ (ℳ'.image (insert (⟨0, by omega⟩ : Fin n)))) + 1 := card_insert_le _ _
    _ ≤ #(ℳ'.image (insert (⟨0, by omega⟩ : Fin n))) + 2 :=
        Nat.add_le_add_right (card_insert_le _ _) 1
    _ ≤ #ℳ' + 2 := Nat.add_le_add_right card_image_le 2
    _ = s := by omega
  let S4 : Finset (Fin n) :=
    {⟨0, by omega⟩, ⟨1, by omega⟩, ⟨2, by omega⟩, ⟨2 * s + 1, by omega⟩}
  have hS4_card : #S4 = 4 := by
    rw [card_insert_of_notMem, card_insert_of_notMem, card_pair]
    · simp only [Fin.ext_iff, ne_eq]; omega
    · simp only [mem_insert, mem_singleton, Fin.ext_iff, not_or]; omega
    · simp only [mem_insert, mem_singleton, Fin.ext_iff, not_or]; omega
  have hS4_disj : Disjoint S4 (ℳ.biUnion id) := disjoint_left.mpr fun x hx4 hxℳ ↦ by
    obtain ⟨f, hfℳ, hxf⟩ := mem_biUnion.mp hxℳ
    have hb := hbounds f hfℳ x hxf
    simp only [S4, mem_insert, mem_singleton] at hx4
    rcases hx4 with rfl | rfl | rfl | rfl <;> dsimp at hb <;> omega
  have hcov : S4 ∪ ℳ.biUnion id ⊆ M.biUnion id := fun x hx ↦ by
    rcases mem_union.mp hx with hx4 | hxℳ
    · simp only [S4, mem_insert, mem_singleton] at hx4
      rcases hx4 with rfl | rfl | rfl | rfl
      · exact mem_biUnion.mpr ⟨e₀, mem_insert_of_mem (mem_insert_self _ _), mem_insert_self _ _⟩
      · exact mem_biUnion.mpr ⟨e₀, mem_insert_of_mem (mem_insert_self _ _),
          mem_insert_of_mem (mem_insert_self _ _)⟩
      · exact mem_biUnion.mpr ⟨insert ⟨2, by omega⟩ e, mem_insert_self _ _, mem_insert_self _ _⟩
      · exact mem_biUnion.mpr ⟨e₀, mem_insert_of_mem (mem_insert_self _ _),
          mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _))⟩
    · obtain ⟨f, hfℳ, hxf⟩ := mem_biUnion.mp hxℳ
      by_cases hfe : f = e
      · subst hfe
        exact mem_biUnion.mpr ⟨insert ⟨2, by omega⟩ f, mem_insert_self _ _, mem_insert_of_mem hxf⟩
      · exact mem_biUnion.mpr ⟨insert ⟨0, by omega⟩ f,
          mem_insert_of_mem (mem_insert_of_mem (mem_image_of_mem _ (mem_erase.mpr ⟨hfe, hfℳ⟩))),
          mem_insert_of_mem hxf⟩
  have hℳ_card : #(ℳ.biUnion id) = 2 * (s - 1) := by
    rw [card_biUnion_sized_two hszℳ hpdℳ, card_finOffsetNestedMatching]
  have hbig : 2 * s + 2 ≤ #(M.biUnion id) := calc 2 * s + 2
    _ = #(S4 ∪ ℳ.biUnion id) := by rw [card_union_of_disjoint hS4_disj, hS4_card, hℳ_card]; omega
    _ ≤ #(M.biUnion id) := card_le_card hcov
  have hle := hu.card_biUnion_le_of_subset hMsub hMcard
  omega

private lemma case4_arith_le_extremal {n s k : ℕ} (hs : 3 ≤ s) (hn : 2 * s + 2 ≤ n)
    (hk : k + (s * (s - 1).choose 2 + s.choose 2) ≤ (2 * s + 1).choose 3 + (n - (2 * s + 1))) :
    k ≤ extremalBound n s := by
  by_cases hns : n - (2 * s + 1) ≤ s * (s - 1).choose 2 + s.choose 2
  · exact (by rw [card_extremalF3 (by omega)]; omega : k ≤ #(extremalF3 n s)).trans
      (card_extremalF3_le_extremalBound n s)
  · have hq : (k : ℚ) ≤ (#(extremalF2 n s) : ℚ) := by
      have hk_q : (k : ℚ) + ((s : ℚ) * ((s - 1).choose 2 : ℚ) + (s.choose 2 : ℚ)) ≤
          ((2 * s + 1).choose 3 : ℚ) + ((n - (2 * s + 1) : ℕ) : ℚ) := by exact_mod_cast hk
      have hns_q : (s : ℚ) * ((s - 1).choose 2 : ℚ) + (s.choose 2 : ℚ) ≤
          ((n - (2 * s + 1) : ℕ) : ℚ) := by
        have : s * (s - 1).choose 2 + s.choose 2 ≤ n - (2 * s + 1) := by omega
        exact_mod_cast this
      rw [card_extremalF2_rat (by omega)]
      rw [choose_two_cast_rat_c34, choose_two_cast_rat_c34, choose_three_cast_rat_c34,
        Nat.cast_sub (by omega : 1 ≤ s), Nat.cast_sub (by omega : 2 * s + 1 ≤ n)] at hk_q
      rw [choose_two_cast_rat_c34, choose_two_cast_rat_c34,
        Nat.cast_sub (by omega : 1 ≤ s), Nat.cast_sub (by omega : 2 * s + 1 ≤ n)] at hns_q
      push_cast at hk_q hns_q
      set t : ℚ := (s : ℚ) - 3
      have ht : 0 ≤ t := by
        have hs3q : (3 : ℚ) ≤ (s : ℚ) := by exact_mod_cast hs
        linarith
      have hs_eq : (s : ℚ) = t + 3 := by ring
      set d : ℚ := (n : ℚ) - (2 * (s : ℚ) + 1) - (s : ℚ) * ((s : ℚ) - 1) ^ 2 / 2
      have hd : 0 ≤ d := by
        have hsq : (s : ℚ) * (((s : ℚ) - 1) * ((s : ℚ) - 1 - 1) / 2) +
            (s : ℚ) * ((s : ℚ) - 1) / 2 = (s : ℚ) * ((s : ℚ) - 1) ^ 2 / 2 := by ring
        dsimp only [d]; linarith
      have hident :
          (-(1 / 3 : ℚ) * (s : ℚ) ^ 3 + ((n : ℚ) / 2 - 1) * (s : ℚ) ^ 2 +
            ((n : ℚ) / 2 - 2 / 3) * (s : ℚ)) -
          ((2 * (s : ℚ) + 1) * (2 * (s : ℚ) + 1 - 1) * (2 * (s : ℚ) + 1 - 2) / 6 +
            ((n : ℚ) - (2 * (s : ℚ) + 1)) -
            ((s : ℚ) * (((s : ℚ) - 1) * ((s : ℚ) - 1 - 1) / 2) +
              (s : ℚ) * ((s : ℚ) - 1) / 2)) =
          ((s : ℚ) ^ 2 + (s : ℚ) - 2) / 2 * d +
            (3 * t ^ 5 + 42 * t ^ 4 + 223 * t ^ 3 + 558 * t ^ 2 + 650 * t + 276) / 12 := by
        dsimp only [d]; rw [hs_eq]; ring
      have hcoeff : 0 ≤ ((s : ℚ) ^ 2 + (s : ℚ) - 2) / 2 := by rw [hs_eq]; nlinarith
      have hpoly : 0 ≤
          (3 * t ^ 5 + 42 * t ^ 4 + 223 * t ^ 3 + 558 * t ^ 2 + 650 * t + 276) / 12 := by
        have ht2 : 0 ≤ t ^ 2 := sq_nonneg t
        have ht3 : 0 ≤ t ^ 3 := by rw [pow_succ]; exact mul_nonneg ht2 ht
        have ht4 : 0 ≤ t ^ 4 := by
          rw [show (4 : ℕ) = 2 + 2 by rfl, pow_add]; exact mul_nonneg ht2 ht2
        have ht5 : 0 ≤ t ^ 5 := by rw [pow_succ]; exact mul_nonneg ht4 ht
        linarith
      have hnonneg := add_nonneg (mul_nonneg hcoeff hd) hpoly
      linarith
    exact (by exact_mod_cast hq : k ≤ #(extremalF2 n s)).trans
      (card_extremalF2_le_extremalBound n s)

private lemma case4_critical_shadow {n s : ℕ} (hs : 3 ≤ s) (hn : 2 * s + 2 ≤ n)
    {ℱ : Finset (Finset (Fin n))} (hsz : (ℱ : Set (Finset (Fin n))).Sized 3)
    (hlc : IsLeftCompressed ℱ) (hu : HasUnionProperty s (2 * s + 1) ℱ)
    (hshad : setMatchingNum (∂ ℱ) = s + 1) (hr2 : shiftedCriticalParam (∂ ℱ) = 2) :
    #ℱ ≤ extremalBound n s := by
  have hszS := hsz.shadow
  have hlcS := hlc.shadow
  have hsub_A : ∂ ℱ ⊆ shiftedMatchingGraph n (s + 1) 2 := by
    have h := subset_shiftedMatchingGraph_of_isLeftCompressed hszS hlcS; rwa [hshad, hr2] at h
  have hsdiff_sub : ℱ \ extremalF3 n s ⊆
      (univ \ finInitialSegment n (2 * s + 1)).image
        fun c ↦ ({⟨0, by omega⟩, ⟨1, by omega⟩, c} : Finset (Fin n)) := fun e he ↦ by
    obtain ⟨heℱ, he3⟩ := mem_sdiff.mp he
    obtain ⟨a, b, c, hab, hbc, rfl⟩ := exists_sorted_triple (hsz heℱ)
    have hbc_A := (mem_shiftedMatchingGraph_pair_iff hbc).mp
      (hsub_A (pair_bc_mem_shadow hab hbc heℱ))
    have hc_ge : 2 * s + 1 ≤ c.val := by
      by_contra hlt
      apply he3
      refine mem_extremalF3.mpr ⟨card_triple_of_lt_cs hab hbc, fun x hx ↦ ?_⟩
      simp only [mem_insert, mem_singleton] at hx
      have h1 : a.val < b.val := hab
      have h2 : b.val < c.val := hbc
      rcases hx with rfl | rfl | rfl <;> omega
    have hb2 : b.val < 2 := hbc_A.elim id fun h ↦ by omega
    have h1 : a.val < b.val := hab
    have ha0 : a = ⟨0, by omega⟩ := Fin.ext (by dsimp; omega)
    have hb1 : b = ⟨1, by omega⟩ := Fin.ext (by dsimp; omega)
    refine mem_image.mpr ⟨c, mem_sdiff.mpr ⟨mem_univ c, by rw [mem_finInitialSegment]; omega⟩, ?_⟩
    ext x; simp only [mem_insert, mem_singleton, ha0, hb1]
  by_cases h01 : ({⟨0, by omega⟩, ⟨1, by omega⟩, ⟨2 * s + 1, by omega⟩} : Finset (Fin n)) ∈ ℱ
  · have hdel2 : setMatchingNum (deleteVertices (∂ ℱ) (finInitialSegment n 2)) = s - 1 := by
      have hcrit := setMatchingNum_deleteVertices_shiftedCriticalParam (∂ ℱ)
      rw [hr2, hshad] at hcrit; omega
    have hdel3 : s - 1 ≤ setMatchingNum (deleteVertices (∂ ℱ) (finInitialSegment n 3)) := by
      have hdel_succ : deleteVertices (deleteVertices (∂ ℱ) (finInitialSegment n 2))
          {⟨2, by omega⟩} = deleteVertices (∂ ℱ) (finInitialSegment n 3) := by
        ext f; simp only [mem_deleteVertices, disjoint_left, mem_finInitialSegment]
        refine ⟨fun ⟨⟨hf, hd⟩, h2not⟩ ↦ ⟨hf, fun x hxf hx3 ↦ ?_⟩,
          fun ⟨hf, hd⟩ ↦ ⟨⟨hf, fun x hxf hx2 ↦ hd hxf (by omega)⟩, fun x hxf hx_s ↦
            hd (mem_singleton.mp hx_s ▸ hxf) (by dsimp; omega)⟩⟩
        by_cases hx2 : x.val = 2
        · have hx_eq : x = (⟨2, by omega⟩ : Fin n) := Fin.ext hx2
          exact h2not (hx_eq ▸ hxf) (mem_singleton_self _)
        · exact hd hxf (by omega)
      have hle1 := le_setMatchingNum_deleteVertices_add_card
        (deleteVertices (∂ ℱ) (finInitialSegment n 2)) ({⟨2, by omega⟩} : Finset (Fin n))
      rw [hdel_succ, hdel2, card_singleton] at hle1
      by_contra hlt
      have hle := le_shiftedCriticalParam (𝒢 := ∂ ℱ) (i := 3) (by omega)
      omega
    set ℳ := finOffsetNestedMatching n 3 (s - 1) (by omega)
    have hℳsub : ℳ ⊆ deleteVertices (∂ ℱ) (finInitialSegment n 3) :=
      finOffsetNestedMatching_subset_deleteVertices_of_isLeftCompressed hszS hlcS hdel3 (by omega)
    have hclaim3 := case4_claim3 hs hn hlc hu h01 hℳsub
    have h232s : ({⟨2, by omega⟩, ⟨3, by omega⟩, ⟨2 * s, by omega⟩} : Finset (Fin n)) ∉ ℱ := by
      intro hm
      have he0 : ({⟨3, by omega⟩, ⟨2 * s, by omega⟩} : Finset (Fin n)) ∈ ℳ := by
        refine mem_finOffsetNestedMatching.mpr ⟨⟨0, by omega⟩, ?_⟩
        have h1 : (⟨3 + 0, by omega⟩ : Fin n) = ⟨3, by omega⟩ := Fin.ext rfl
        have h2 : (⟨3 + 2 * (s - 1) - 1 - 0, by omega⟩ : Fin n) = ⟨2 * s, by omega⟩ :=
          Fin.ext (by dsimp only; omega)
        dsimp only; rw [h1, h2]
      exact disjoint_left.mp hclaim3 (mem_vertexLink.mpr ⟨by simp [Fin.ext_iff]; omega, hm⟩) he0
    have h2ss : ({⟨2, by omega⟩, ⟨s + 1, by omega⟩, ⟨s + 2, by omega⟩} : Finset (Fin n)) ∉ ℱ := by
      intro hm
      have hes : ({⟨s + 1, by omega⟩, ⟨s + 2, by omega⟩} : Finset (Fin n)) ∈ ℳ := by
        refine mem_finOffsetNestedMatching.mpr ⟨⟨s - 2, by omega⟩, ?_⟩
        have h1 : (⟨3 + (s - 2), by omega⟩ : Fin n) = ⟨s + 1, by omega⟩ :=
          Fin.ext (by dsimp only; omega)
        have h2 : (⟨3 + 2 * (s - 1) - 1 - (s - 2), by omega⟩ : Fin n) = ⟨s + 2, by omega⟩ :=
          Fin.ext (by dsimp only; omega)
        dsimp only; rw [h1, h2]
      exact disjoint_left.mp hclaim3 (mem_vertexLink.mpr ⟨by simp [Fin.ext_iff]; omega, hm⟩) hes
    set A : Finset (Fin n) := univ.filter fun x : Fin n ↦ 2 ≤ x.val ∧ x.val < s + 2
    set B : Finset (Fin n) := univ.filter fun x : Fin n ↦ s + 2 ≤ x.val ∧ x.val < 2 * s + 1
    have hA_card : #A = s := by
      have him : A.image Fin.val = Ico 2 (s + 2) := by
        ext m; simp only [A, mem_image, mem_filter, mem_univ, true_and, mem_Ico]
        exact ⟨fun ⟨x, hx, hxm⟩ ↦ hxm ▸ hx, fun ⟨h1, h2⟩ ↦ ⟨⟨m, by omega⟩, ⟨h1, h2⟩, rfl⟩⟩
      rw [← card_image_of_injective _ Fin.val_injective, him, Nat.card_Ico]; omega
    have hB_card : #B = s - 1 := by
      have him : B.image Fin.val = Ico (s + 2) (2 * s + 1) := by
        ext m; simp only [B, mem_image, mem_filter, mem_univ, true_and, mem_Ico]
        exact ⟨fun ⟨x, hx, hxm⟩ ↦ hxm ▸ hx, fun ⟨h1, h2⟩ ↦ ⟨⟨m, by omega⟩, ⟨h1, h2⟩, rfl⟩⟩
      rw [← card_image_of_injective _ Fin.val_injective, him, Nat.card_Ico]; omega
    have hAB_disj : Disjoint A B := disjoint_left.mpr fun x hxA hxB ↦ by
      have h1 := (mem_filter.mp hxA).2; have h2 := (mem_filter.mp hxB).2; omega
    set D₁ := (A ×ˢ B.powersetCard 2).image fun p ↦ insert p.1 p.2
    set D₂ := (A.powersetCard 2).image fun P ↦ insert (⟨2 * s, by omega⟩ : Fin n) P
    have hinter_D₁ : ∀ {a : Fin n} {P : Finset (Fin n)}, a ∈ A → P ⊆ B → insert a P ∩ B = P :=
      fun ha hPB ↦ by
        ext x; simp only [mem_inter, mem_insert]
        exact ⟨fun ⟨hx, hxB⟩ ↦ hx.elim (fun h ↦ (disjoint_left.mp hAB_disj ha (h ▸ hxB)).elim) id,
          fun hx ↦ ⟨Or.inr hx, hPB hx⟩⟩
    have hD₁_card : #D₁ = s * (s - 1).choose 2 := by
      rw [card_image_of_injOn, card_product, card_powersetCard, hA_card, hB_card]
      intro p₁ hp₁ p₂ hp₂ heq
      dsimp only at heq
      obtain ⟨ha₁, hP₁⟩ := mem_product.mp (mem_coe.mp hp₁)
      obtain ⟨ha₂, hP₂⟩ := mem_product.mp (mem_coe.mp hp₂)
      have hPeq : p₁.2 = p₂.2 := by
        rw [← hinter_D₁ ha₁ (mem_powersetCard.mp hP₁).1, heq,
          hinter_D₁ ha₂ (mem_powersetCard.mp hP₂).1]
      have ha₁_not : p₁.1 ∉ p₂.2 := fun h ↦
        disjoint_left.mp hAB_disj ha₁ ((mem_powersetCard.mp hP₂).1 h)
      exact Prod.ext ((mem_insert.mp (heq ▸ mem_insert_self _ _)).resolve_right ha₁_not) hPeq
    have hD₂_card : #D₂ = s.choose 2 := by
      rw [card_image_of_injOn, card_powersetCard, hA_card]
      intro P₁ hP₁ P₂ hP₂ heq
      dsimp only at heq
      have hnot : ∀ P ∈ A.powersetCard 2, (⟨2 * s, by omega⟩ : Fin n) ∉ P := fun P hP hm ↦ by
        have hb := (mem_filter.mp ((mem_powersetCard.mp hP).1 hm)).2; dsimp at hb; omega
      rw [← erase_insert (hnot P₁ (mem_coe.mp hP₁)), heq, erase_insert (hnot P₂ (mem_coe.mp hP₂))]
    have hD₁D₂_disj : Disjoint D₁ D₂ := disjoint_left.mpr fun f hf1 hf2 ↦ by
      obtain ⟨⟨a, P⟩, hp, rfl⟩ := mem_image.mp hf1
      obtain ⟨ha, hP⟩ := mem_product.mp hp
      obtain ⟨Q, hQ, heq⟩ := mem_image.mp hf2
      have h2 : #(insert a P ∩ B) = 2 := by
        rw [hinter_D₁ ha (mem_powersetCard.mp hP).1, (mem_powersetCard.mp hP).2]
      have h1 : #(insert (⟨2 * s, by omega⟩ : Fin n) Q ∩ B) = 1 := by
        have hi : insert (⟨2 * s, by omega⟩ : Fin n) Q ∩ B = {⟨2 * s, by omega⟩} := by
          ext x; simp only [mem_inter, mem_insert, mem_singleton]
          exact ⟨fun ⟨hx, hxB⟩ ↦ hx.elim id fun h ↦
              (disjoint_left.mp hAB_disj ((mem_powersetCard.mp hQ).1 h) hxB).elim,
            fun hx ↦ ⟨Or.inl hx, hx ▸ mem_filter.mpr ⟨mem_univ _, by dsimp; omega⟩⟩⟩
        rw [hi, card_singleton]
      rw [heq] at h1
      have h2' : #(insert a P ∩ B) = 1 := h1
      omega
    have hD₁_sub : D₁ ⊆ extremalF3 n s := fun f hf ↦ by
      obtain ⟨⟨a, P⟩, hp, rfl⟩ := mem_image.mp hf
      obtain ⟨ha, hP⟩ := mem_product.mp hp
      obtain ⟨hPB, hP2⟩ := mem_powersetCard.mp hP
      refine mem_extremalF3.mpr ⟨by
        rw [card_insert_of_notMem (fun h ↦ disjoint_left.mp hAB_disj ha (hPB h)), hP2],
        fun x hx ↦ ?_⟩
      rcases mem_insert.mp hx with rfl | hxP
      · have h := (mem_filter.mp ha).2; dsimp at h; omega
      · have h := (mem_filter.mp (hPB hxP)).2; omega
    have hD₂_sub : D₂ ⊆ extremalF3 n s := fun f hf ↦ by
      obtain ⟨P, hP, rfl⟩ := mem_image.mp hf
      obtain ⟨hPA, hP2⟩ := mem_powersetCard.mp hP
      refine mem_extremalF3.mpr ⟨by
        rw [card_insert_of_notMem (fun h ↦ by
          have := (mem_filter.mp (hPA h)).2; dsimp at this; omega), hP2],
        fun x hx ↦ ?_⟩
      rcases mem_insert.mp hx with rfl | hxP
      · dsimp; omega
      · have h := (mem_filter.mp (hPA hxP)).2; omega
    have hD₁_disj : Disjoint D₁ ℱ := disjoint_left.mpr fun f hf1 hfℱ ↦ by
      obtain ⟨⟨a, P⟩, hp, rfl⟩ := mem_image.mp hf1
      obtain ⟨ha, hP⟩ := mem_product.mp hp
      obtain ⟨hPB, hP2⟩ := mem_powersetCard.mp hP
      obtain ⟨b, c, hbc, rfl⟩ := exists_sorted_pair hP2
      have ha_b : 2 ≤ a.val ∧ a.val < s + 2 := (mem_filter.mp ha).2
      have hb_b : s + 2 ≤ b.val ∧ b.val < 2 * s + 1 := (mem_filter.mp (hPB (mem_insert_self _ _))).2
      have hc_b : s + 2 ≤ c.val ∧ c.val < 2 * s + 1 :=
        (mem_filter.mp (hPB (mem_insert_of_mem (mem_singleton_self _)))).2
      have hab : a < b := Fin.lt_def.mpr (by omega)
      have hbc' : b.val < c.val := hbc
      exact notMem_of_isLeftCompressed_triple hlc
        (Fin.lt_def.mpr (by dsimp; omega)) (Fin.lt_def.mpr (by dsimp; omega)) hab hbc
        (Fin.le_def.mpr (by dsimp; omega)) (Fin.le_def.mpr (by dsimp; omega))
        (Fin.le_def.mpr (by dsimp; omega)) h2ss hfℱ
    have hD₂_disj : Disjoint D₂ ℱ := disjoint_left.mpr fun f hf2 hfℱ ↦ by
      obtain ⟨P, hP, rfl⟩ := mem_image.mp hf2
      obtain ⟨hPA, hP2⟩ := mem_powersetCard.mp hP
      obtain ⟨a, b, hab, rfl⟩ := exists_sorted_pair hP2
      have ha_b : 2 ≤ a.val ∧ a.val < s + 2 := (mem_filter.mp (hPA (mem_insert_self _ _))).2
      have hb_b : 2 ≤ b.val ∧ b.val < s + 2 :=
        (mem_filter.mp (hPA (mem_insert_of_mem (mem_singleton_self _)))).2
      let v : Fin n := ⟨2 * s, by omega⟩
      have heq : insert v ({a, b} : Finset (Fin n)) = {a, b, v} := by
        ext x; simp only [mem_insert, mem_singleton]; tauto
      rw [heq] at hfℱ
      have h1 : a.val < b.val := hab
      exact notMem_of_isLeftCompressed_triple hlc
        (Fin.lt_def.mpr (by dsimp; omega)) (Fin.lt_def.mpr (by dsimp; omega)) hab
        (Fin.lt_def.mpr (by dsimp [v]; omega))
        (Fin.le_def.mpr (by dsimp; omega)) (Fin.le_def.mpr (by dsimp; omega)) le_rfl h232s hfℱ
    have hF3_inter := card_sdiff_add_le_of_subset inter_subset_right (union_subset hD₁_sub hD₂_sub)
      ((disjoint_union_left.mpr ⟨hD₁_disj, hD₂_disj⟩).mono_right inter_subset_left)
    rw [card_union_of_disjoint hD₁D₂_disj, hD₁_card, hD₂_card,
      card_extremalF3 (by omega)] at hF3_inter
    have hF3_sdiff : #(ℱ \ extremalF3 n s) ≤ n - (2 * s + 1) :=
      ((card_le_card hsdiff_sub).trans card_image_le).trans_eq (by
        rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin,
          card_finInitialSegment_of_le (by omega)])
    have hsplit := card_sdiff_add_card_inter ℱ (extremalF3 n s)
    exact case4_arith_le_extremal hs hn (by omega)
  · have hℱ_sub_F3 : ℱ ⊆ extremalF3 n s := fun e he ↦ by
      by_contra hnot
      obtain ⟨c, hc, rfl⟩ := mem_image.mp (hsdiff_sub (mem_sdiff.mpr ⟨he, hnot⟩))
      have hnc := (mem_sdiff.mp hc).2
      rw [mem_finInitialSegment] at hnc
      exact notMem_of_isLeftCompressed_triple hlc
        (Fin.lt_def.mpr (by dsimp; omega)) (Fin.lt_def.mpr (by dsimp; omega))
        (Fin.lt_def.mpr (by dsimp; omega)) (Fin.lt_def.mpr (by dsimp; omega))
        le_rfl le_rfl (Fin.le_def.mpr (by dsimp; omega)) h01 he
    exact (card_le_card hℱ_sub_F3).trans (card_extremalF3_le_extremalBound n s)

/-! ### 3. Main critical-shadow lemma -/

/-- **Lemma 3.5 (Critical-shadow case)**: for `3 ≤ s`, `2 * s + 2 ≤ n`, and any `3`-uniform
left-compressed family `ℱ` on `Fin n` satisfying `HasUnionProperty s (2 * s + 1)` and
`setMatchingNum (∂ ℱ) = s + 1`, the cardinality of `ℱ` is at most `extremalBound n s`. -/
theorem lemma_critical_shadow {n s : ℕ} (hs : 3 ≤ s) (hn : 2 * s + 2 ≤ n)
    {ℱ : Finset (Finset (Fin n))} (hsz : (ℱ : Set (Finset (Fin n))).Sized 3)
    (hlc : IsLeftCompressed ℱ) (hu : HasUnionProperty s (2 * s + 1) ℱ)
    (hshad : setMatchingNum (∂ ℱ) = s + 1) :
    #ℱ ≤ extremalBound n s := by
  set r : ℕ := shiftedCriticalParam (∂ ℱ)
  have hr_le : r ≤ s + 1 := hshad ▸ shiftedCriticalParam_le (∂ ℱ)
  by_cases hr3 : 3 ≤ r
  · have hsub_A : ∂ ℱ ⊆ shiftedMatchingGraph n (s + 1) r := by
      have h := subset_shiftedMatchingGraph_of_isLeftCompressed hsz.shadow hlc.shadow
      rwa [hshad] at h
    exact case1_critical_shadow hs hn hsz hsub_A hr3 hr_le
  · rcases (by omega : r = 0 ∨ r = 1 ∨ r = 2) with hr0 | hr1 | hr2
    · exact case2_critical_shadow hs hn hsz hlc hu hshad hr0
    · exact case3_critical_shadow hs hn hsz hlc hu hshad hr1
    · exact case4_critical_shadow hs hn hsz hlc hu hshad hr2

end Papers.arxiv_2206_06218
