module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Max Kapur, Sung-Pil Hong, "The College
   Application Problem", arXiv:2205.01869, https://arxiv.org/abs/2205.01869. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Computability.Complexity.Knapsack

import PaperLib.Computability.Complexity.PolynomialTime.Basic
import PaperLib.Computability.Complexity.PolynomialTime.Composition

/-!
# Deterministic Polynomial-Time Rank Sorting of Knapsack Items

Formalizes deterministic lexicographic rank sorting (`itemRank`, `rankEquiv`, `rankInv`,
`rankSortItems`) for binary knapsack item lists and proves that inverse-rank computation is
polynomial-time computable (`computableInPolyTime_rankInv`), supporting the Section 4.1 Karp
reduction in `Papers/arxiv_2205_01869/NPCompleteness.lean`. All declarations live in
`namespace Papers.arxiv_2205_01869`.

## Main declarations

* `itemRank`, `itemRank_def`, `rankEquiv`: strict lexicographic `(utility, index)` rank and
  induced bijection on `Fin items.length`.
* `rankInv`, `rankInv_def`, `rankInv_eq_symm`: inverse rank lookup.
* `rankSortItems`, `rankSortItems_def`, `length_rankSortItems`, `rankSortItems_perm`,
  `rankSortItems_pairwise`: utility-sorted item permutation.
* `computableInPolyTime_rankInv`: polynomial-time unary computability of `rankInv`.

## Source correspondence

* Section 4.1, Theorem proof (line 1000, sorting knapsack items in nondecreasing utility order):
  `itemRank`, `rankInv`, `rankSortItems`, `rankSortItems_perm`, `rankSortItems_pairwise`,
  `computableInPolyTime_rankInv`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2205_01869

open Computability

/-! ### 3. Deterministic Polynomial-Time Rank Sorting of Knapsack Items -/

section RankSort

/-- Deterministic strict rank of index `j` within `items` under the lexicographic key
`(utility, index)`, equal to the number of indices `i < items.length` strictly preceding `j`. -/
def itemRank (items : List (ℕ × ℕ)) (j : ℕ) : ℕ :=
  ((List.range items.length).filter fun i ↦
    decide ((items.getD i (0, 0)).1 < (items.getD j (0, 0)).1 ∨
      ((items.getD i (0, 0)).1 = (items.getD j (0, 0)).1 ∧ i < j))).length

/-- Definitional formula for `itemRank`. -/
theorem itemRank_def (items : List (ℕ × ℕ)) (j : ℕ) :
    itemRank items j = ((List.range items.length).filter fun i ↦
      decide ((items.getD i (0, 0)).1 < (items.getD j (0, 0)).1 ∨
        ((items.getD i (0, 0)).1 = (items.getD j (0, 0)).1 ∧ i < j))).length := rfl

private lemma itemRank_eq_card (items : List (ℕ × ℕ)) (j : ℕ) :
    itemRank items j = ((Finset.range items.length).filter fun i ↦
      (items.getD i (0, 0)).1 < (items.getD j (0, 0)).1 ∨
        ((items.getD i (0, 0)).1 = (items.getD j (0, 0)).1 ∧ i < j)).card := by
  rw [itemRank_def, ← List.toFinset_card_of_nodup (List.Nodup.filter _ List.nodup_range)]
  congr 1; ext i; simp

/-- Every in-range item index has strict lexicographic rank strictly below `items.length`. -/
theorem itemRank_lt_length (items : List (ℕ × ℕ)) {j : ℕ} (hj : j < items.length) :
    itemRank items j < items.length := by
  rw [itemRank_eq_card]
  calc ((Finset.range items.length).filter _).card
      < (Finset.range items.length).card := Finset.card_lt_card
        ⟨Finset.filter_subset _ _, fun hsub ↦ by
          have hj_mem : j ∈ Finset.filter _ (Finset.range items.length) :=
            hsub (Finset.mem_range.mpr hj)
          simp only [Finset.mem_filter] at hj_mem; omega⟩
    _ = items.length := Finset.card_range _

private lemma itemRank_strictMono_lt (items : List (ℕ × ℕ)) {i j : ℕ}
    (hi : i < items.length)
    (hlt : (items.getD i (0, 0)).1 < (items.getD j (0, 0)).1 ∨
      ((items.getD i (0, 0)).1 = (items.getD j (0, 0)).1 ∧ i < j)) :
    itemRank items i < itemRank items j := by
  rw [itemRank_eq_card, itemRank_eq_card]
  refine Finset.card_lt_card ⟨fun x hx ↦ ?_, fun hsub ↦ ?_⟩
  · simp only [Finset.mem_filter, Finset.mem_range] at hx ⊢
    refine ⟨hx.1, ?_⟩
    rcases hx.2 with h1 | ⟨h1, h2⟩
    · rcases hlt with h3 | ⟨h3, _⟩ <;> [exact Or.inl (h1.trans h3); exact Or.inl (h3 ▸ h1)]
    · rcases hlt with h3 | ⟨h3, h4⟩
      · exact Or.inl (h1 ▸ h3)
      · exact Or.inr ⟨h1.trans h3, h2.trans h4⟩
  · have hi_mem : i ∈ (Finset.range items.length).filter fun x ↦
        (items.getD x (0, 0)).1 < (items.getD j (0, 0)).1 ∨
          ((items.getD x (0, 0)).1 = (items.getD j (0, 0)).1 ∧ x < j) := by
      simp only [Finset.mem_filter, Finset.mem_range]; exact ⟨hi, hlt⟩
    have := hsub hi_mem
    simp only [Finset.mem_filter] at this; omega

/-- Strict lexicographic rank `itemRank items` is injective on indices `< items.length`. -/
theorem itemRank_injective (items : List (ℕ × ℕ)) {i j : ℕ}
    (hi : i < items.length) (hj : j < items.length) (heq : itemRank items i = itemRank items j) :
    i = j := by
  rcases lt_trichotomy i j with hij | rfl | hij
  · have hlt : (items.getD i (0, 0)).1 < (items.getD j (0, 0)).1 ∨
        (items.getD i (0, 0)).1 = (items.getD j (0, 0)).1 ∧ i < j ∨
        (items.getD j (0, 0)).1 < (items.getD i (0, 0)).1 := by omega
    rcases hlt with h | h | h
    · exact absurd heq (itemRank_strictMono_lt items hi (Or.inl h)).ne
    · exact absurd heq (itemRank_strictMono_lt items hi (Or.inr h)).ne
    · exact absurd heq (itemRank_strictMono_lt items hj (Or.inl h)).ne'
  · rfl
  · have hlt : (items.getD j (0, 0)).1 < (items.getD i (0, 0)).1 ∨
        (items.getD j (0, 0)).1 = (items.getD i (0, 0)).1 ∧ j < i ∨
        (items.getD i (0, 0)).1 < (items.getD j (0, 0)).1 := by omega
    rcases hlt with h | h | h
    · exact absurd heq (itemRank_strictMono_lt items hj (Or.inl h)).ne'
    · exact absurd heq (itemRank_strictMono_lt items hj (Or.inr h)).ne'
    · exact absurd heq (itemRank_strictMono_lt items hi (Or.inl h)).ne

/-- Strict lexicographic rank bijection on item indices `Fin items.length`. -/
noncomputable def rankEquiv (items : List (ℕ × ℕ)) :
    Fin items.length ≃ Fin items.length :=
  Equiv.ofBijective (fun j : Fin items.length ↦ ⟨itemRank items j.1, itemRank_lt_length items j.2⟩)
    ((Finite.injective_iff_bijective).mp fun j₁ j₂ h ↦
      Fin.ext (itemRank_injective items j₁.2 j₂.2 (congrArg Fin.val h)))

/-- Inverse rank index mapping rank `r` to the unique `j < items.length` with `itemRank items j = r`
(or `0` out of range). -/
def rankInv (items : List (ℕ × ℕ)) (r : ℕ) : ℕ :=
  ∑ j ∈ Finset.range items.length, if itemRank items j = r then j else 0

/-- Definitional formula for `rankInv`. -/
theorem rankInv_def (items : List (ℕ × ℕ)) (r : ℕ) :
    rankInv items r = ∑ j ∈ Finset.range items.length, if itemRank items j = r then j else 0 :=
  rfl

/-- `rankInv items r.1` equals the index `(rankEquiv items).symm r`. -/
theorem rankInv_eq_symm (items : List (ℕ × ℕ)) (r : Fin items.length) :
    rankInv items r.1 = ((rankEquiv items).symm r).1 := by
  let j₀ := (rankEquiv items).symm r
  have hj₀ : itemRank items j₀.1 = r.1 := congrArg Fin.val ((rankEquiv items).apply_symm_apply r)
  rw [rankInv_def]
  have heq : (∑ j ∈ Finset.range items.length, if itemRank items j = r.1 then j else 0) =
      ∑ j ∈ Finset.range items.length, if j = j₀.1 then j₀.1 else 0 := by
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hjm := Finset.mem_range.mp hj
    by_cases hjj : j = j₀.1
    · subst hjj; simp [hj₀]
    · have hne : itemRank items j ≠ r.1 := fun h ↦
        hjj (itemRank_injective items hjm j₀.2 (h.trans hj₀.symm))
      simp [hjj, hne]
  rw [heq, Finset.sum_ite_eq' (Finset.range items.length) j₀.1 (fun _ ↦ j₀.1)]
  exact ite_eq_left_iff.mpr fun h ↦ absurd (Finset.mem_range.mpr j₀.2) h

/-- Sorted item list in nondecreasing utility order by deterministic rank permutation. -/
def rankSortItems (items : List (ℕ × ℕ)) : List (ℕ × ℕ) :=
  (List.range items.length).map fun r ↦ items.getD (rankInv items r) (0, 0)

/-- Definitional formula for `rankSortItems`. -/
theorem rankSortItems_def (items : List (ℕ × ℕ)) :
    rankSortItems items =
      (List.range items.length).map fun r ↦ items.getD (rankInv items r) (0, 0) := rfl

/-- `rankSortItems items` has the same length as `items`. -/
@[simp, grind =]
theorem length_rankSortItems (items : List (ℕ × ℕ)) :
    (rankSortItems items).length = items.length := by
  simp [rankSortItems_def]

/-- `rankSortItems items` is a permutation of `items`. -/
theorem rankSortItems_perm (items : List (ℕ × ℕ)) : (rankSortItems items).Perm items := by
  let e := rankEquiv items
  have hperm_fin : ((List.finRange items.length).map e.symm).Perm (List.finRange items.length) := by
    refine List.perm_of_nodup_nodup_toFinset_eq
      ((List.nodup_finRange items.length).map e.symm.injective) (List.nodup_finRange _) ?_
    ext x
    simp only [List.mem_toFinset, List.mem_map, List.mem_finRange, true_and]
    exact ⟨fun _ ↦ trivial, fun _ ↦ ⟨e x, e.symm_apply_apply x⟩⟩
  have hmap_perm := hperm_fin.map fun j : Fin items.length ↦ items[j.1]'j.2
  have hrhs : (List.finRange items.length).map (fun j : Fin items.length ↦ items[j.1]'j.2) =
      items := by
    refine List.ext_getElem (by simp) fun j hj _ ↦ ?_
    simp
  have hlhs : ((List.finRange items.length).map e.symm).map (fun j : Fin items.length ↦
      items[j.1]'j.2) = rankSortItems items := by
    rw [rankSortItems_def, List.map_map]
    refine List.ext_getElem (by simp) fun r hr _ ↦ ?_
    simp only [List.length_map, List.length_finRange] at hr
    simp only [List.getElem_map, List.getElem_range, List.getElem_finRange,
      Function.comp_apply, rankInv_eq_symm items ⟨r, hr⟩, List.getD_eq_getElem?_getD]
    rw [List.getElem?_eq_getElem (e.symm ⟨r, hr⟩).2]
    rfl
  exact (hlhs ▸ hmap_perm).trans (by rw [hrhs])

/-- The utilities of `rankSortItems items` are sorted in nondecreasing order. -/
theorem rankSortItems_pairwise (items : List (ℕ × ℕ)) :
    ((rankSortItems items).map Prod.fst).Pairwise (· ≤ ·) := by
  rw [List.pairwise_iff_getElem]
  intro r₁ r₂ hr₁ hr₂ hlt
  simp only [List.length_map, length_rankSortItems] at hr₁ hr₂
  simp only [List.getElem_map, rankSortItems_def, List.getElem_map, List.getElem_range]
  rw [rankInv_eq_symm items ⟨r₁, hr₁⟩, rankInv_eq_symm items ⟨r₂, hr₂⟩]
  set j₁ := (rankEquiv items).symm ⟨r₁, hr₁⟩
  set j₂ := (rankEquiv items).symm ⟨r₂, hr₂⟩
  have hrk₁ : itemRank items j₁.1 = r₁ :=
    congrArg Fin.val ((rankEquiv items).apply_symm_apply ⟨r₁, hr₁⟩)
  have hrk₂ : itemRank items j₂.1 = r₂ :=
    congrArg Fin.val ((rankEquiv items).apply_symm_apply ⟨r₂, hr₂⟩)
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem j₁.2, List.getElem?_eq_getElem j₂.2,
    Option.getD_some, Option.getD_some]
  by_contra hnot
  have hgt : (items.getD j₂.1 (0, 0)).1 < (items.getD j₁.1 (0, 0)).1 := by
    simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem j₁.2,
      List.getElem?_eq_getElem j₂.2, Option.getD_some]
    omega
  have hlt_rk := itemRank_strictMono_lt items j₂.2 (Or.inl hgt)
  omega

/-- Computing the inverse rank `rankInv K.items r` in unary is polynomial-time computable. -/
theorem computableInPolyTime_rankInv :
    ComputableInPolyTime (encodeProdList encodeKnapsack unaryUnit) unaryUnit
      (fun q : KnapsackInstance × ℕ ↦ rankInv q.1.items q.2) := by
  let enc := encodeProdList encodeKnapsack unaryUnit
  let encJ := encodeProdList enc unaryUnit
  let encJI := encodeProdList encJ unaryUnit
  have hE_ji : ComputableInPolyTime encJI encodeKnapsack (fun q ↦ q.1.1.1) :=
    ((computableInPolyTime_fst encJ unaryUnit).comp
      (computableInPolyTime_fst enc unaryUnit)).comp
      (computableInPolyTime_fst encodeKnapsack unaryUnit)
  have hj_ji : ComputableInPolyTime encJI unaryUnit (fun q ↦ q.1.2) :=
    (computableInPolyTime_fst encJ unaryUnit).comp (computableInPolyTime_snd enc unaryUnit)
  have hi_ji : ComputableInPolyTime encJI unaryUnit (fun q ↦ q.2) :=
    computableInPolyTime_snd encJ unaryUnit
  have hU (idxFn : ((KnapsackInstance × ℕ) × ℕ) × ℕ → ℕ)
      (hidx : ComputableInPolyTime encJI unaryUnit idxFn) :
      ComputableInPolyTime encJI encodeBinaryNat
        (fun q ↦ (q.1.1.1.items.map Prod.fst).getD (idxFn q) 0) :=
    ((hE_ji.comp computableInPolyTime_utilities_knapsack).prodMk hidx).comp
      computableInPolyTime_getD_binaryNatList
  have hUi := hU _ hi_ji
  have hUj := hU _ hj_ji
  have hPred : ComputableInPolyTime encJI encodeBool
      (fun q : ((KnapsackInstance × ℕ) × ℕ) × ℕ ↦
        decide ((q.1.1.1.items.getD q.2 (0, 0)).1 < (q.1.1.1.items.getD q.1.2 (0, 0)).1 ∨
          ((q.1.1.1.items.getD q.2 (0, 0)).1 = (q.1.1.1.items.getD q.1.2 (0, 0)).1 ∧
            q.2 < q.1.2))) := by
    have hp := ((hUi.prodMk hUj).comp computableInPolyTime_lt_binary).or
      (((hUi.prodMk hUj).comp computableInPolyTime_eq_binary).and
        ((hi_ji.prodMk hj_ji).comp computableInPolyTime_lt_unary))
    refine hp.of_eq fun q ↦ ?_
    have hmap_getD (k : ℕ) :
        (q.1.1.1.items.map Prod.fst).getD k 0 = (q.1.1.1.items.getD k (0, 0)).1 := by
      simp [List.getD_eq_getElem?_getD, List.getElem?_map]; cases q.1.1.1.items[k]? <;> rfl
    simp only [Function.comp_apply, hmap_getD, Bool.decide_or, Bool.decide_and]
  have hRankJ : ComputableInPolyTime encJ unaryUnit
      (fun q : (KnapsackInstance × ℕ) × ℕ ↦ itemRank q.1.1.items q.2) := by
    have hbound : ComputableInPolyTime encJ unaryUnit
        (fun q : (KnapsackInstance × ℕ) × ℕ ↦ q.1.1.items.length) :=
      (computableInPolyTime_fst enc unaryUnit).comp
        ((computableInPolyTime_fst encodeKnapsack unaryUnit).comp
          computableInPolyTime_numItems_knapsack)
    exact (hbound.count_lt hPred).of_eq fun _ ↦ rfl
  let step : ((KnapsackInstance × ℕ) × ℕ) × List Bool → List Bool :=
    fun p ↦ if itemRank p.1.1.1.items p.1.2 = p.1.1.2 then List.replicate p.1.2 true else p.2
  have hstep : ComputableInPolyTime (encodeProdList encJ (id : List Bool → List Bool))
      (id : List Bool → List Bool) step := by
    have hcond : ComputableInPolyTime (encodeProdList encJ (id : List Bool → List Bool)) encodeBool
        (fun p ↦ decide (itemRank p.1.1.1.items p.1.2 = p.1.1.2)) :=
      (((computableInPolyTime_fst encJ (id : List Bool → List Bool)).comp hRankJ).prodMk
        ((computableInPolyTime_fst encJ (id : List Bool → List Bool)).comp
          ((computableInPolyTime_fst enc unaryUnit).comp
            (computableInPolyTime_snd encodeKnapsack unaryUnit)))).comp
        computableInPolyTime_eq_unary
    have hrep : ComputableInPolyTime (encodeProdList encJ (id : List Bool → List Bool))
        (id : List Bool → List Bool) (fun p ↦ List.replicate p.1.2 true) :=
      (((computableInPolyTime_fst encJ (id : List Bool → List Bool)).comp
          (computableInPolyTime_snd enc unaryUnit)).prodMk
        (computableInPolyTime_const _ encodeBool true)).comp computableInPolyTime_list_replicate
    exact (ComputableInPolyTime.ite hcond hrep
      (computableInPolyTime_snd encJ (id : List Bool → List Bool))).of_eq fun _ ↦ by
        simp only [decide_eq_true_eq]; rfl
  have hinv : ∀ (q : KnapsackInstance × ℕ) (k : ℕ), k ≤ q.1.items.length →
      (iterUnary step (fun _ ↦ []) q k).length =
        ∑ j ∈ Finset.range k, if itemRank q.1.items j = q.2 then j else 0 := fun q k hk ↦ by
    induction k with
    | zero => simp
    | succ k' ih =>
      rw [iterUnary_succ, Finset.sum_range_succ]
      have hk' : k' < q.1.items.length := hk
      dsimp only [step]
      split_ifs with hrk
      · have hzero : (∑ j ∈ Finset.range k', if itemRank q.1.items j = q.2 then j else 0) = 0 :=
          Finset.sum_eq_zero fun j hj ↦ by
            have hjk := (Finset.mem_range.mp hj).trans hk'
            have hne : itemRank q.1.items j ≠ q.2 := fun h ↦ by
              have := itemRank_injective q.1.items hjk hk' (h.trans hrk.symm)
              have := Finset.mem_range.mp hj; omega
            simp [hne]
        rw [List.length_replicate, hzero, zero_add]
      · rw [ih (Nat.le_of_succ_le hk), add_zero]
  have hm_le : ∀ K : KnapsackInstance, K.items.length ≤ (encodeKnapsack K).length :=
    fun K ↦ by
      have h1 := length_le_length_encodeBinaryNatList (knapsackFlatList K)
      rw [length_knapsackFlatList, ← encodeKnapsack_def] at h1; omega
  have hbound : ComputableInPolyTime enc unaryUnit
      (fun q : KnapsackInstance × ℕ ↦ q.1.items.length) :=
    (computableInPolyTime_fst encodeKnapsack unaryUnit).comp computableInPolyTime_numItems_knapsack
  have hiter := hbound.iterate_unary (computableInPolyTime_const _ (id : List Bool → List Bool) [])
    hstep Polynomial.X fun q k hk ↦ by
      rw [hinv q k hk, Polynomial.eval_X, length_encodeProdList]
      have hle : (∑ j ∈ Finset.range k, if itemRank q.1.items j = q.2 then j else 0) ≤
          q.1.items.length := by
        by_cases hex : ∃ j₀ ∈ Finset.range k, itemRank q.1.items j₀ = q.2
        · obtain ⟨j₀, hj₀, hr₀⟩ := hex
          have hsum_eq : (∑ j ∈ Finset.range k, if itemRank q.1.items j = q.2 then j else 0) =
              j₀ := by
            rw [Finset.sum_eq_single j₀]
            · simp [hr₀]
            · intro j hj hne
              have hjk := (Finset.mem_range.mp hj).trans_le hk
              have hj₀k := (Finset.mem_range.mp hj₀).trans_le hk
              have hnr : itemRank q.1.items j ≠ q.2 := fun h ↦
                hne (itemRank_injective q.1.items hjk hj₀k (h.trans hr₀.symm))
              simp [hnr]
            · intro hnot; exact absurd hj₀ hnot
          rw [hsum_eq]; exact ((Finset.mem_range.mp hj₀).trans_le hk).le
        · push Not at hex
          rw [Finset.sum_eq_zero fun j hj ↦ by simp [hex j hj]]
          exact Nat.zero_le _
      exact hle.trans ((hm_le q.1).trans (Nat.le_add_right _ _))
  exact (hiter.comp (computableInPolyTime_length (id : List Bool → List Bool))).of_eq fun q ↦ by
    dsimp only [Function.comp_apply]
    exact hinv q q.1.items.length le_rfl

end RankSort

end Papers.arxiv_2205_01869
