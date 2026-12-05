/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anthony D. Forbes, "Group divisible designs
   with block size five: direct constructions", arXiv:2211.14124,
   https://arxiv.org/abs/2211.14124. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2211_14124.TypeOneLow
public import Papers.arxiv_2211_14124.TypeOneHigh
public import Papers.arxiv_2211_14124.TypeTwoToSix
public import Papers.arxiv_2211_14124.TypeEight
public import Papers.arxiv_2211_14124.TypeNineToEleven
public import Papers.arxiv_2211_14124.TypeTwelveLow
public import Papers.arxiv_2211_14124.TypeTwelveHigh
public import Papers.arxiv_2211_14124.TypeThirteenToSixteen
public import Papers.arxiv_2211_14124.TypeSeventeenToTwentyFour
public import Papers.arxiv_2211_14124.TypeTwentyFiveToTwentyNine
public import Papers.arxiv_2211_14124.TypeThirtyTwoToMixed


/-!
# Theorem 1.1: Existence of 233 Group Divisible Designs with Block Size Five

Aggregates all 233 direct component-wise cyclic-shift `5`-GDD constructions from Anthony D. Forbes,
*Group divisible designs with block size five: direct constructions* (`arXiv:2211.14124`),
establishing Theorem 1.1 together with cardinality and pairwise
distinctness of all 233 listed group-size multisets.

## Main declarations

- `Papers.arxiv_2211_14124.fiveGDDTypeSpecs`: ordered list of all 233 type specifications in
  Theorem 1.1.
- `Papers.arxiv_2211_14124.fiveGDDTypes`: ordered list of all 233 group-size multisets.
- `Papers.arxiv_2211_14124.fiveGDDTypes_length`: there are exactly 233 listed types.
- `Papers.arxiv_2211_14124.fiveGDDTypes_nodup`: all 233 listed group-size multisets are
  pairwise distinct.
- `Papers.arxiv_2211_14124.exists_5GDD_of_mem_fiveGDDTypes`: Theorem 1.1 — every one of the 233
  listed types admits a `5`-GDD.
-/

namespace Papers.arxiv_2211_14124

open BlockDesign

@[expose] public section

/-- Ordered list of all 233 `5`-GDD type specifications in Theorem 1.1,
in the exact order stated in the paper. -/
def fiveGDDTypeSpecs : List (List (ℕ × ℕ)) := [
  [(1, 48), (9, 1)], [(1, 60), (9, 1)], [(1, 60), (13, 1)], [(1, 68), (9, 1)],
  [(1, 72), (17, 1)], [(1, 80), (9, 1)], [(1, 80), (13, 1)], [(1, 80), (25, 1)],
  [(1, 84), (21, 1)], [(1, 88), (9, 1)], [(1, 92), (17, 1)], [(1, 96), (25, 1)],
  [(1, 100), (9, 1)], [(1, 100), (13, 1)], [(1, 100), (25, 1)], [(1, 104), (21, 1)],
  [(1, 108), (9, 1)], [(1, 108), (29, 1)], [(1, 112), (17, 1)], [(1, 124), (21, 1)],
  [(1, 128), (9, 1)], [(1, 128), (29, 1)], [(1, 132), (17, 1)], [(1, 132), (37, 1)],
  [(1, 136), (25, 1)], [(1, 144), (21, 1)], [(1, 144), (41, 1)], [(1, 148), (29, 1)],
  [(1, 152), (17, 1)], [(1, 152), (37, 1)], [(1, 156), (25, 1)], [(1, 156), (45, 1)],
  [(1, 160), (33, 1)], [(1, 164), (21, 1)], [(1, 164), (41, 1)], [(1, 168), (29, 1)],
  [(1, 168), (49, 1)], [(1, 172), (17, 1)], [(1, 176), (25, 1)], [(1, 176), (45, 1)],
  [(1, 184), (21, 1)], [(1, 184), (41, 1)], [(1, 188), (29, 1)], [(1, 192), (17, 1)],
  [(1, 192), (37, 1)], [(1, 192), (57, 1)], [(1, 196), (25, 1)], [(1, 196), (45, 1)],
  [(2, 32), (14, 1)], [(2, 40), (6, 1)], [(2, 48), (18, 1)], [(2, 52), (14, 1)],
  [(2, 56), (10, 1)], [(2, 60), (6, 1)], [(3, 20), (11, 1)], [(3, 28), (7, 1)],
  [(3, 32), (11, 1)], [(3, 36), (15, 1)], [(5, 24), (25, 1)], [(5, 28), (25, 1)],
  [(5, 32), (25, 1)], [(5, 32), (45, 1)], [(5, 36), (45, 1)], [(5, 40), (45, 1)],
  [(5, 44), (25, 1)], [(5, 44), (45, 1)], [(6, 16), (10, 1)], [(8, 8), (12, 1)],
  [(8, 10), (16, 1)], [(8, 10), (20, 1)], [(8, 14), (28, 1)], [(8, 15), (4, 1)],
  [(8, 15), (16, 1)], [(8, 15), (24, 1)], [(8, 15), (36, 1)], [(8, 16), (20, 1)],
  [(8, 17), (16, 1)], [(8, 18), (32, 1)], [(8, 20), (44, 1)], [(8, 21), (20, 1)],
  [(8, 21), (40, 1)], [(8, 22), (16, 1)], [(8, 22), (36, 1)], [(8, 23), (32, 1)],
  [(8, 24), (28, 1)], [(8, 25), (4, 1)], [(8, 25), (24, 1)], [(8, 26), (20, 1)],
  [(8, 27), (16, 1)], [(8, 28), (12, 1)], [(9, 8), (1, 1)], [(9, 12), (13, 1)],
  [(9, 16), (5, 1)], [(9, 16), (25, 1)], [(9, 20), (17, 1)], [(9, 20), (29, 1)],
  [(9, 20), (37, 1)], [(9, 20), (49, 1)], [(9, 28), (1, 1)], [(10, 10), (18, 1)],
  [(10, 20), (38, 1)], [(11, 20), (19, 1)], [(12, 5), (8, 1)], [(12, 10), (8, 1)],
  [(12, 10), (16, 1)], [(12, 10), (28, 1)], [(12, 11), (20, 1)], [(12, 12), (4, 1)],
  [(12, 12), (24, 1)], [(12, 13), (8, 1)], [(12, 13), (28, 1)], [(12, 14), (32, 1)],
  [(12, 15), (8, 1)], [(12, 15), (16, 1)], [(12, 15), (28, 1)], [(12, 15), (36, 1)],
  [(12, 15), (48, 1)], [(12, 16), (20, 1)], [(12, 16), (40, 1)], [(12, 17), (4, 1)],
  [(12, 17), (24, 1)], [(12, 17), (44, 1)], [(12, 18), (8, 1)], [(12, 18), (28, 1)],
  [(12, 18), (48, 1)], [(12, 19), (32, 1)], [(12, 19), (52, 1)], [(12, 20), (8, 1)],
  [(12, 21), (20, 1)], [(12, 21), (40, 1)], [(12, 21), (60, 1)], [(12, 22), (4, 1)],
  [(12, 22), (24, 1)], [(12, 22), (44, 1)], [(12, 22), (64, 1)], [(12, 23), (28, 1)],
  [(12, 23), (48, 1)], [(12, 23), (68, 1)], [(12, 24), (32, 1)], [(12, 24), (52, 1)],
  [(12, 27), (4, 1)], [(13, 8), (17, 1)], [(13, 12), (1, 1)], [(13, 12), (21, 1)],
  [(13, 12), (41, 1)], [(13, 16), (5, 1)], [(13, 16), (25, 1)], [(13, 20), (1, 1)],
  [(14, 8), (6, 1)], [(16, 6), (20, 1)], [(16, 7), (12, 1)], [(16, 8), (4, 1)],
  [(16, 9), (36, 1)], [(16, 10), (8, 1)], [(16, 10), (20, 1)], [(16, 10), (28, 1)],
  [(16, 10), (36, 1)], [(16, 10), (40, 1)], [(16, 11), (20, 1)], [(16, 11), (40, 1)],
  [(16, 12), (12, 1)], [(16, 12), (52, 1)], [(16, 13), (4, 1)], [(16, 13), (24, 1)],
  [(16, 13), (44, 1)], [(16, 14), (36, 1)], [(16, 15), (8, 1)], [(16, 15), (28, 1)],
  [(16, 16), (20, 1)], [(16, 16), (40, 1)], [(16, 17), (12, 1)], [(17, 8), (13, 1)],
  [(17, 8), (33, 1)], [(17, 12), (9, 1)], [(17, 12), (29, 1)], [(17, 12), (49, 1)],
  [(17, 16), (5, 1)], [(20, 8), (40, 1)], [(20, 9), (40, 1)], [(20, 10), (36, 1)],
  [(20, 10), (40, 1)], [(20, 11), (40, 1)], [(21, 8), (9, 1)], [(21, 8), (29, 1)],
  [(21, 12), (17, 1)], [(23, 8), (7, 1)], [(24, 6), (20, 1)], [(24, 7), (8, 1)],
  [(24, 7), (28, 1)], [(24, 8), (16, 1)], [(24, 8), (36, 1)], [(24, 9), (4, 1)],
  [(24, 9), (44, 1)], [(24, 10), (4, 1)], [(24, 10), (12, 1)], [(24, 10), (32, 1)],
  [(24, 11), (20, 1)], [(25, 8), (5, 1)], [(25, 8), (45, 1)], [(28, 6), (20, 1)],
  [(28, 6), (40, 1)], [(28, 7), (16, 1)], [(28, 7), (36, 1)], [(28, 8), (12, 1)],
  [(28, 8), (32, 1)], [(28, 8), (52, 1)], [(28, 9), (8, 1)], [(28, 9), (48, 1)],
  [(28, 10), (4, 1)], [(28, 10), (24, 1)], [(29, 8), (1, 1)], [(29, 8), (21, 1)],
  [(32, 6), (20, 1)], [(32, 6), (40, 1)], [(32, 7), (4, 1)], [(32, 7), (24, 1)],
  [(32, 7), (44, 1)], [(32, 8), (8, 1)], [(32, 8), (28, 1)], [(32, 9), (12, 1)],
  [(36, 6), (20, 1)], [(36, 6), (40, 1)], [(36, 7), (12, 1)], [(36, 7), (32, 1)],
  [(36, 8), (24, 1)], [(40, 6), (20, 1)], [(44, 6), (20, 1)], [(44, 6), (40, 1)],
  [(44, 7), (8, 1)], [(48, 6), (20, 1)], [(1, 16), (9, 5)], [(1, 46), (5, 3)], [(4, 5), (8, 5)]
]

/-- Ordered list of all 233 `5`-GDD group-size multisets in Theorem 1.1. -/
def fiveGDDTypes : List (Multiset ℕ) :=
  fiveGDDTypeSpecs.map gddType

end

public section

private lemma fiveGDDTypeSpecs_eq_concat :
    fiveGDDTypeSpecs =
      typeOneLowSpecs ++
      typeOneHighSpecs ++
      typeTwoToSixSpecs ++
      typeEightSpecs ++
      typeNineToElevenSpecs ++
      typeTwelveLowSpecs ++
      typeTwelveHighSpecs ++
      typeThirteenToSixteenSpecs ++
      typeSeventeenToTwentyFourSpecs ++
      typeTwentyFiveToTwentyNineSpecs ++
      typeThirtyTwoToMixedSpecs := by
  decide +kernel

/-- Theorem 1.1 lists exactly 233 type specifications. -/
theorem fiveGDDTypeSpecs_length : fiveGDDTypeSpecs.length = 233 := by
  decide +kernel

/-- Theorem 1.1 lists exactly 233 group-size multisets. -/
theorem fiveGDDTypes_length : fiveGDDTypes.length = 233 := by
  simp [fiveGDDTypes, fiveGDDTypeSpecs_length]

private def isTwoTermSpecBool : List (ℕ × ℕ) → Bool
  | [(g₁, u₁), (g₂, u₂)] => decide (g₁ ≠ g₂ ∧ 0 < u₁ ∧ 0 < u₂)
  | _ => false

private def normTwoTermSpec : List (ℕ × ℕ) → List (ℕ × ℕ)
  | [(g₁, u₁), (g₂, u₂)] =>
    if g₁ ≤ g₂ then [(g₁, u₁), (g₂, u₂)] else [(g₂, u₂), (g₁, u₁)]
  | s => s

private def listNodupSpec : List (List (ℕ × ℕ)) → Bool
  | [] => true
  | x :: xs => !(xs.any (· == x)) && listNodupSpec xs

private lemma nodup_of_listNodupSpec {L : List (List (ℕ × ℕ))}
    (h : listNodupSpec L = true) : L.Nodup := by
  induction L with
  | nil => exact List.nodup_nil
  | cons x xs ih =>
    simp only [listNodupSpec, Bool.and_eq_true, Bool.not_eq_true', List.any_eq_false,
      beq_iff_eq] at h
    exact List.nodup_cons.mpr ⟨fun hx ↦ h.1 x hx rfl, ih h.2⟩

private lemma eq_of_map_nodup {α β : Type*} {f : α → β} {L : List α}
    (h : (L.map f).Nodup) {a b : α} (ha : a ∈ L) (hb : b ∈ L) (hf : f a = f b) : a = b := by
  induction L with
  | nil => simp at ha
  | cons x xs ih =>
    rw [List.map_cons, List.nodup_cons] at h
    rcases List.mem_cons.mp ha with rfl | ha' <;> rcases List.mem_cons.mp hb with rfl | hb'
    · rfl
    · exact False.elim (h.1 (List.mem_map.mpr ⟨b, hb', hf.symm⟩))
    · exact False.elim (h.1 (List.mem_map.mpr ⟨a, ha', hf⟩))
    · exact ih h.2 ha' hb'

private lemma normTwoTermSpec_eq_of_gddType_eq {s₁ s₂ : List (ℕ × ℕ)}
    (h₁ : isTwoTermSpecBool s₁ = true) (h₂ : isTwoTermSpecBool s₂ = true)
    (heq : gddType s₁ = gddType s₂) : normTwoTermSpec s₁ = normTwoTermSpec s₂ := by
  match s₁, s₂ with
  | [(g₁, u₁), (g₂, u₂)], [(h₁', v₁), (h₂', v₂)] =>
    simp only [isTwoTermSpecBool, decide_eq_true_eq] at h₁ h₂
    rcases h₁ with ⟨hgne, hu₁, hu₂⟩
    rcases h₂ with ⟨hhne, hv₁, hv₂⟩
    have hcnt : ∀ x : ℕ,
        (if g₁ = x then u₁ else 0) + (if g₂ = x then u₂ else 0) =
        (if h₁' = x then v₁ else 0) + (if h₂' = x then v₂ else 0) := by
      intro x
      have hc := congrArg (Multiset.count x) heq
      simp only [gddType_cons, gddType_nil, add_zero, Multiset.count_add,
        Multiset.count_replicate] at hc
      exact hc
    have hc1 := hcnt g₁
    have hc2 := hcnt g₂
    simp only [↓reduceIte, hgne, hgne.symm] at hc1 hc2
    simp only [normTwoTermSpec]
    by_cases h11 : h₁' = g₁
    · subst h11
      have hne12 : h₂' ≠ h₁' := hhne.symm
      have hne21 : h₁' ≠ g₂ := hgne
      simp only [hne12, hne21, ↓reduceIte] at hc1 hc2
      by_cases h22 : h₂' = g₂
      · subst h22
        simp only [↓reduceIte] at hc2
        have hu1v1 : u₁ = v₁ := by omega
        have hu2v2 : u₂ = v₂ := by omega
        subst hu1v1; subst hu2v2; rfl
      · simp only [h22, ↓reduceIte] at hc2; omega
    · simp only [h11, ↓reduceIte] at hc1
      by_cases h12 : h₂' = g₁
      · subst h12
        simp only [↓reduceIte] at hc1
        have hne22 : h₂' ≠ g₂ := hgne
        simp only [hne22, ↓reduceIte] at hc2
        by_cases h21 : h₁' = g₂
        · subst h21
          simp only [↓reduceIte] at hc2
          have hu1v2 : u₁ = v₂ := by omega
          have hu2v1 : u₂ = v₁ := by omega
          subst hu1v2; subst hu2v1
          split_ifs <;> first | rfl | omega
        · simp only [h21, ↓reduceIte] at hc2; omega
      · simp only [h12, ↓reduceIte] at hc1; omega
  | [], _ => simp [isTwoTermSpecBool] at h₁
  | [_], _ => simp [isTwoTermSpecBool] at h₁
  | _ :: _ :: _ :: _, _ => simp [isTwoTermSpecBool] at h₁
  | [_, _], [] => simp [isTwoTermSpecBool] at h₂
  | [_, _], [_] => simp [isTwoTermSpecBool] at h₂
  | [_, _], _ :: _ :: _ :: _ => simp [isTwoTermSpecBool] at h₂

private lemma fiveGDDTypeSpecs_map_norm_nodup :
    (fiveGDDTypeSpecs.map normTwoTermSpec).Nodup :=
  nodup_of_listNodupSpec (by decide +kernel)

/-- All 233 type specifications in `fiveGDDTypeSpecs` are syntactically distinct. -/
theorem fiveGDDTypeSpecs_nodup : fiveGDDTypeSpecs.Nodup :=
  List.Nodup.of_map normTwoTermSpec fiveGDDTypeSpecs_map_norm_nodup

/-- All 233 group-size multisets in Theorem 1.1 are pairwise distinct. -/
theorem fiveGDDTypes_nodup : fiveGDDTypes.Nodup := by
  have hall : fiveGDDTypeSpecs.all isTwoTermSpecBool = true := by decide +kernel
  have hnorm_nd := fiveGDDTypeSpecs_map_norm_nodup
  rw [fiveGDDTypes]
  refine List.Nodup.map_on ?_ fiveGDDTypeSpecs_nodup
  intro s₁ hs₁ s₂ hs₂ htype
  have h1 : isTwoTermSpecBool s₁ = true := List.all_eq_true.mp hall s₁ hs₁
  have h2 : isTwoTermSpecBool s₂ = true := List.all_eq_true.mp hall s₂ hs₂
  have hnorm_eq : normTwoTermSpec s₁ = normTwoTermSpec s₂ :=
    normTwoTermSpec_eq_of_gddType_eq h1 h2 htype
  exact eq_of_map_nodup hnorm_nd hs₁ hs₂ hnorm_eq

/-- Every type specification in `fiveGDDTypeSpecs` admits a `5`-GDD. -/
theorem exists_5GDD_of_mem_fiveGDDTypeSpecs :
    ∀ spec ∈ fiveGDDTypeSpecs, ExistsGDD 5 (gddType spec) := by
  intro spec hspec
  rw [fiveGDDTypeSpecs_eq_concat] at hspec
  simp only [List.mem_append] at hspec
  rcases hspec with ((((((((((h | h) | h) | h) | h) | h) | h) | h) | h) | h) | h)
  · exact exists_5GDD_of_mem_typeOneLowSpecs spec h
  · exact exists_5GDD_of_mem_typeOneHighSpecs spec h
  · exact exists_5GDD_of_mem_typeTwoToSixSpecs spec h
  · exact exists_5GDD_of_mem_typeEightSpecs spec h
  · exact exists_5GDD_of_mem_typeNineToElevenSpecs spec h
  · exact exists_5GDD_of_mem_typeTwelveLowSpecs spec h
  · exact exists_5GDD_of_mem_typeTwelveHighSpecs spec h
  · exact exists_5GDD_of_mem_typeThirteenToSixteenSpecs spec h
  · exact exists_5GDD_of_mem_typeSeventeenToTwentyFourSpecs spec h
  · exact exists_5GDD_of_mem_typeTwentyFiveToTwentyNineSpecs spec h
  · exact exists_5GDD_of_mem_typeThirtyTwoToMixedSpecs spec h

/-- **Theorem 1.1**: Every one of the 233 group-size multisets listed
in `fiveGDDTypes` admits a `5`-GDD. -/
theorem exists_5GDD_of_mem_fiveGDDTypes :
    ∀ T ∈ fiveGDDTypes, ExistsGDD 5 T := by
  intro T hT
  rcases List.mem_map.mp hT with ⟨spec, hspec, rfl⟩
  exact exists_5GDD_of_mem_fiveGDDTypeSpecs spec hspec

end

end Papers.arxiv_2211_14124
